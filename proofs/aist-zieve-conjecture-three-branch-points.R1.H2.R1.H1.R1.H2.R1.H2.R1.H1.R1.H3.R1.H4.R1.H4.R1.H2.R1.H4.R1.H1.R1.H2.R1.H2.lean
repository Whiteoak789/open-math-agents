import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

-- Proof for aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2
-- Credit: @pokemonlover1234

/-!
# Universal F3-A Low-Regime Dm <= 2 Certificate Producer (Leaf H2)

Constructs dummy valid `S5Op` items realizing the input degree and `dF` weight profiles
and runs `s5_F3A_terminal_Dm2_gen` to produce the theta-decomposition certificate.
-/

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2

open Equiv Equiv.Perm
open Multiset (replicate)
open Finset (univ)
open OMA.S_aist_zieve_conjecture_three_branch_points


private lemma s5_lt0_len2 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 2 ≤ M) :
    0 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt1_len2 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 2 ≤ M) :
    1 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt0_len {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 3 ≤ M) :
    0 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt1_len {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 3 ≤ M) :
    1 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt0_len4 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 4 ≤ M) :
    0 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt1_len4 {α : Type*} {L : List α} {M : ℕ} (hl : L.length = M) (hM : 4 ≤ M) :
    1 < L.length := hl.symm ▸ Nat.lt_of_lt_of_le (by decide) hM

private lemma s5_lt_succ_len {α : Type*} {L : List α} {i M : ℕ} (hl : L.length = M) (hi : i < M - 1) :
    i + 1 < L.length := hl.symm ▸ Nat.add_lt_of_lt_sub hi


private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega



private lemma list_2bin_pack_ivt :
    ∀ (L : List ℕ) {s1 s3 C1 C3 X : ℕ},
      L.length = s1 + s3 → (∀ x ∈ L, x ≤ X) →
      (L.drop s3).sum ≤ C1 → (L.drop s1).sum ≤ C3 →
      L.sum + X ≤ C1 + C3 + 1 →
      ∃ L1 L3 : List ℕ,
        L1.length = s1 ∧ L3.length = s3 ∧
        (L1 : Multiset ℕ) + (L3 : Multiset ℕ) = (L : Multiset ℕ) ∧
        L1.sum ≤ C1 ∧ L3.sum ≤ C3 := by
  intro L
  induction L with
  | nil =>
    intro s1 s3 C1 C3 X hlen _ _ _ _
    have h0 : s1 = 0 ∧ s3 = 0 := by simp at hlen; omega
    rcases h0 with ⟨rfl, rfl⟩
    exact ⟨[], [], rfl, rfl, by simp, Nat.zero_le _, Nat.zero_le _⟩
  | cons a rest ih =>
    intro s1 s3 C1 C3 X hlen hle hmin1 hmin3 hsum
    have haX : a ≤ X := hle a (by simp)
    have hle_r : ∀ x ∈ rest, x ≤ X := fun x hx => hle x (by simp [hx])
    by_cases hs1 : s1 = 0
    · subst hs1
      refine ⟨[], a :: rest, rfl, by simp at hlen ⊢; omega, by simp, Nat.zero_le _, ?_⟩
      simpa using hmin3
    · by_cases hs3 : s3 = 0
      · subst hs3
        refine ⟨a :: rest, [], by simp at hlen ⊢; omega, rfl, by simp, ?_, Nat.zero_le _⟩
        simpa using hmin1
      · by_cases hfit : a + (rest.drop s3).sum ≤ C1
        · have hmin3' : (rest.drop (s1 - 1)).sum ≤ C3 := by
            have hd : (a :: rest).drop s1 = rest.drop (s1 - 1) := by
              cases s1 with | zero => omega | succ k => simp
            rwa [hd] at hmin3
          rcases ih (s1 := s1 - 1) (s3 := s3) (C1 := C1 - a) (C3 := C3) (X := X)
            (by simp at hlen; omega) hle_r (by omega) hmin3'
            (by simp only [List.sum_cons] at hsum; omega) with
            ⟨R1, R3, hl1, hl3, hms, hs1', hs3'⟩
          refine ⟨a :: R1, R3, by simp [hl1]; omega, hl3, ?_, by simp; omega, hs3'⟩
          simp only [← Multiset.cons_coe, Multiset.cons_add, hms]
        · have htake_le : (rest.take (s3 - 1)).sum ≤ (rest.take s3).sum := by
            have htd : rest.take s3 = rest.take (s3 - 1) ++ (rest.drop (s3 - 1)).take 1 := by
              have h1 : s3 = (s3 - 1) + 1 := by omega
              conv_lhs => rw [h1, List.take_add]
            rw [htd, List.sum_append]; omega
          have htd_sum : (rest.take s3).sum + (rest.drop s3).sum = rest.sum := by
            rw [← List.sum_append, List.take_append_drop]
          have hmin1' : (rest.drop (s3 - 1)).sum ≤ C1 := by
            have hd : (a :: rest).drop s3 = rest.drop (s3 - 1) := by
              cases s3 with | zero => omega | succ k => simp
            rwa [hd] at hmin1
          refine ⟨rest.drop (s3 - 1), a :: rest.take (s3 - 1),
            by simp at hlen ⊢; omega, by simp at hlen ⊢; omega, ?_, hmin1', ?_⟩
          · have hcat : (rest.drop (s3 - 1) : Multiset ℕ) + (rest.take (s3 - 1) : Multiset ℕ) =
                (rest : Multiset ℕ) := by
              rw [add_comm, Multiset.coe_add, List.take_append_drop]
            simp only [← Multiset.cons_coe, Multiset.add_cons, hcat]
          · simp only [List.sum_cons] at hsum ⊢; omega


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


private lemma list_pairwise_ge_getElem {α : Type*} {r : α → α → Prop} {L : List α}
    (hpw : List.Pairwise r L) {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    r (L[i]'(by omega)) (L[j]'hj) :=
  List.pairwise_iff_getElem.mp hpw i j (by omega) hj hij


private lemma list_exists_min_by {α : Type*} (L : List α) (hne : L ≠ []) (f : α → ℕ) :
    ∃ j : ℕ, ∃ hj : j < L.length, ∀ k (hk : k < L.length), f (L[j]'hj) ≤ f (L[k]'hk) := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨0, by simp, fun k hk => ?_⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; exact le_rfl
    | cons b bs =>
      rcases ih (by simp) with ⟨j, hj, hmin⟩
      by_cases ha : f a ≤ f ((b :: bs)[j]'hj)
      · refine ⟨0, by simp, fun k hk => ?_⟩
        cases k with
        | zero => exact le_rfl
        | succ k' =>
          have hk' : k' < (b :: bs).length := by simp at hk ⊢; omega
          exact le_trans ha (hmin k' hk')
      · refine ⟨j + 1, by simp at hj ⊢; omega, fun k hk => ?_⟩
        cases k with
        | zero => simp; omega
        | succ k' =>
          have hk' : k' < (b :: bs).length := by simp at hk ⊢; omega
          simpa using hmin k' hk'


private def s5DcapInt (b_cur c_in : List S5Item) : ℕ :=
  ((b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))).sum


private def s5DcapAll (b_cur c_in : List S5Item) : ℕ :=
  min ((b_cur.headD ⟨3, []⟩).deg - 3) ((c_in.headD ⟨3, []⟩).deg - 3) + s5DcapInt b_cur c_in


private def s5EndCap (b_cur c_in : List S5Item) : ℕ :=
  let eb0 := (b_cur.headD ⟨3, []⟩).deg - 3
  let ec0 := (c_in.headD ⟨3, []⟩).deg - 3
  let max_ec := ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0
  let max_eb := ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0
  min eb0 max_ec + min ec0 max_eb


private def s5DiagPrefix : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: rest, rem => min a rem :: s5DiagPrefix rest (rem - min a rem)


private lemma s5DiagPrefix_length : ∀ (L : List ℕ) (rem : ℕ), (s5DiagPrefix L rem).length = L.length
  | [], _ => rfl
  | _ :: rest, rem => by simp [s5DiagPrefix, s5DiagPrefix_length rest]


private lemma s5DiagPrefix_props :
    ∀ (L : List ℕ) (rem : ℕ),
      (s5DiagPrefix L rem).length = L.length ∧
      (∀ i (hi : i < L.length), (s5DiagPrefix L rem)[i]'(by rw [s5DiagPrefix_length]; exact hi) ≤ L[i]'hi) ∧
      (s5DiagPrefix L rem).sum = min rem L.sum ∧
      (L.sum ≤ rem → s5DiagPrefix L rem = L)
  | [], rem => by simp [s5DiagPrefix]
  | a :: rest, rem => by
    rcases s5DiagPrefix_props rest (rem - min a rem) with ⟨hl, hle, hsum, hfull⟩
    refine ⟨by simp [s5DiagPrefix, hl], ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp [s5DiagPrefix]
      | succ k => simpa [s5DiagPrefix] using hle k (by simp at hi; omega)
    · simp only [s5DiagPrefix, List.sum_cons, hsum]; omega
    · intro hge
      simp only [List.sum_cons] at hge
      have hmin : min a rem = a := Nat.min_eq_left (by omega)
      rw [hmin] at hfull
      rw [s5DiagPrefix, hmin, hfull (by omega)]


private def s5DiagCaps (b_cur c_in : List S5Item) : List ℕ :=
  (b_cur.tail.zip c_in.tail).map (fun p => min (p.1.deg - 2) (p.2.deg - 2))


private lemma s5_sum_tail_deg_eq_zero :
    ∀ (m : ℕ) (La : List S5Item) (ua va : List ℕ)
      (_ : La.length = m) (_ : ua.length = m) (_ : va.length = m),
      (∀ i (hi : i < m), 2 + ua[i]'(by omega) + va[i]'(by omega) = (La[i]'(by omega)).deg) →
      2 * m + ua.sum + va.sum = (La.map S5Item.deg).sum
  | 0, La, ua, va, h1, h2, h3, _ => by
    cases La <;> cases ua <;> cases va <;> simp at h1 h2 h3 ⊢
  | m + 1, La, ua, va, h1, h2, h3, hp => by
    cases La with | nil => simp at h1 | cons b Lb =>
    cases ua with | nil => simp at h2 | cons ub ub' =>
    cases va with | nil => simp at h3 | cons vb vb' =>
    have hp0 := hp 0 (by omega); simp at hp0
    have hpr := s5_sum_tail_deg_eq_zero m Lb ub' vb' (by simp at h1; omega) (by simp at h2; omega)
      (by simp at h3; omega) (fun i hi => by simpa using hp (i + 1) (by omega))
    simp only [List.map_cons, List.sum_cons]; omega


private lemma s5_sum_tail_deg_eq :
    ∀ (n : ℕ) (L : List S5Item) (u v : List ℕ) (k x : ℕ)
      (_ : L.length = n) (_ : u.length = n) (_ : v.length = n) (_ : k < n),
      (∀ i (hi : i < n), 2 + u[i]'(by omega) + (if i = k then x else 0) + v[i]'(by omega) =
        (L[i]'(by omega)).deg) →
      2 * n + u.sum + x + v.sum = (L.map S5Item.deg).sum
  | 0, _, _, _, _, _, _, _, _, hk', _ => by omega
  | n + 1, L', u', v', k', x, hL', hu', hv', hk', hpt' => by
    cases L' with | nil => simp at hL' | cons a Lr =>
    cases u' with | nil => simp at hu' | cons ua ur =>
    cases v' with | nil => simp at hv' | cons va vr =>
    have h0 := hpt' 0 (by omega)
    simp only [List.getElem_cons_zero] at h0
    by_cases hk0 : k' = 0
    · subst hk0
      simp only [↓reduceIte] at h0
      have hr := s5_sum_tail_deg_eq_zero n Lr ur vr (by simp at hL'; omega) (by simp at hu'; omega)
        (by simp at hv'; omega)
        (fun i hi => by have := hpt' (i + 1) (by omega); simp at this; exact this)
      simp only [List.map_cons, List.sum_cons]; omega
    · simp only [if_neg (Ne.symm hk0), add_zero] at h0
      have hr := s5_sum_tail_deg_eq n Lr ur vr (k' - 1) x (by simp at hL'; omega)
        (by simp at hu'; omega) (by simp at hv'; omega) (by omega) (fun i hi => by
          have := hpt' (i + 1) (by omega)
          have hiff : (i + 1 = k') ↔ (i = k' - 1) := by omega
          simpa [hiff] using this)
      simp only [List.map_cons, List.sum_cons]; omega


private lemma s5_fin_exists_max :
    ∀ (n : ℕ) (_ : 1 ≤ n) (f : Fin n → ℕ),
      ∃ j : Fin n, ∀ i : Fin n, f i ≤ f j := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ k ih =>
    intro _ f
    by_cases hk : k = 0
    · subst hk
      refine ⟨⟨0, by omega⟩, fun i => ?_⟩
      have hi0 : i = ⟨0, by omega⟩ := by ext; omega
      rw [hi0]
    · rcases ih (by omega) (fun i : Fin k => f i.castSucc) with ⟨j0, hj0⟩
      by_cases hcmp : f j0.castSucc ≤ f (Fin.last k)
      · refine ⟨Fin.last k, fun i => ?_⟩
        by_cases hil : i.val = k
        · have : i = Fin.last k := by ext; exact hil
          rw [this]
        · exact le_trans (hj0 ⟨i.val, by omega⟩) hcmp
      · refine ⟨j0.castSucc, fun i => ?_⟩
        by_cases hil : i.val = k
        · have : i = Fin.last k := by ext; exact hil
          rw [this]; omega
        · exact hj0 ⟨i.val, by omega⟩


private lemma s5_diag_dom_arith (b0 c0 bi ci di rem0 rbe rcs : ℕ)
    (ie is_ : Bool)
    (hb0 : 3 ≤ b0) (hc0 : 3 ≤ c0) (hbi : 2 ≤ bi) (hci : 2 ≤ ci)
    (hbi_le : bi ≤ b0) (hci_le : ci ≤ c0)
    (hrem0_le : rem0 ≤ min (b0 - 3) (c0 - 3))
    (hrb_le : bi - 2 - di ≤ rbe) (hrc_le : ci - 2 - di ≤ rcs)
    (hfull_or : 0 < rem0 → bi - 2 - di = 0 ∨ ci - 2 - di = 0)
    (hie : ie = true → bi - 2 - di = rbe)
    (his : is_ = true → ci - 2 - di = rcs) :
    let d_end := min rem0 rbe
    let d_start := min (rem0 - d_end) rcs
    let d_00 := rem0 - d_end - d_start
    let eb0 := b0 - 3 - d_00 - d_start
    let ec0 := c0 - 3 - d_00 - d_end
    (bi - 2 - di - (if ie = true then d_end else 0)) +
      (ci - 2 - di - (if is_ = true then d_start else 0)) ≤ eb0 + ec0 + 2 := by
  intro d_end d_start d_00 eb0 ec0
  have hrb_ub : bi - 2 - di ≤ b0 - 2 := by omega
  have hrc_ub : ci - 2 - di ≤ c0 - 2 := by omega
  by_cases hrem0 : rem0 = 0
  · have hd1 : d_end = 0 := by dsimp only [d_end]; omega
    have hd2 : d_start = 0 := by dsimp only [d_start]; omega
    have hd3 : d_00 = 0 := by dsimp only [d_00]; omega
    dsimp only [eb0, ec0]; rw [hd1, hd2, hd3]; split_ifs <;> omega
  · rcases hfull_or (by omega) with h0 | h0
    · rw [h0]; simp only [Nat.zero_sub, zero_add]
      by_cases his_t : is_ = true
      · have hreq := his his_t
        rw [if_pos his_t, hreq]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega
      · rw [if_neg his_t, Nat.sub_zero]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega
    · rw [h0]; simp only [Nat.zero_sub, add_zero]
      by_cases hie_t : ie = true
      · have hreq := hie hie_t
        rw [if_pos hie_t, hreq]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega
      · rw [if_neg hie_t, Nat.sub_zero]
        dsimp only [eb0, ec0, d_00, d_start, d_end]
        omega


private lemma s5_diag_all_dom_bounds {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len2 hclen hM2)).deg)
    (d_00 d_start d_end rem0 eb0 ec0 : ℕ) (js je : Fin (M - 1))
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1)
    (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (rem_b rem_c : Fin (M - 1) → ℕ)
    (hrem_b_eq : ∀ i : Fin (M - 1),
      rem_b i = (b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2 -
        d_int[i.val]'(hdil.symm ▸ i.isLt))
    (hrem_c_eq : ∀ i : Fin (M - 1),
      rem_c i = (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 -
        d_int[i.val]'(hdil.symm ▸ i.isLt))
    (hje_max : ∀ i : Fin (M - 1), rem_b i ≤ rem_b je)
    (hjs_max : ∀ i : Fin (M - 1), rem_c i ≤ rem_c js)
    (hrem0_le : rem0 ≤ min ((b_cur[0]'(s5_lt0_len2 hblen hM2)).deg - 3)
      ((c_in[0]'(s5_lt0_len2 hclen hM2)).deg - 3))
    (hd_end : d_end = min rem0 (rem_b je))
    (hd_start : d_start = min (rem0 - d_end) (rem_c js))
    (hd_00 : d_00 = rem0 - d_end - d_start)
    (heb0 : eb0 = (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg - 3 - d_00 - d_start)
    (hec0 : ec0 = (c_in[0]'(s5_lt0_len2 hclen hM2)).deg - 3 - d_00 - d_end)
    (hrem_split : d_00 + d_start + d_end = rem0)
    (heb_get : ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) = rem_b ⟨i, hi⟩ - (if i = je.val then d_end else 0))
    (hec_get : ∀ i (hi : i < M - 1),
      ec_int[i]'(hecl.symm ▸ hi) = rem_c ⟨i, hi⟩ - (if i = js.val then d_start else 0))
    (hfull_zero : ∀ i : Fin (M - 1), 0 < rem0 → rem_b i = 0 ∨ rem_c i = 0) :
    (0 < d_start → 0 < d_end → js ≠ je) ∧
    (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) ∧
    (0 < d_00 → ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0) ∧
    (∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0 + 2) := by
  have _ := sr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hds hde heq
    have hrem_pos : 0 < rem0 := by clear * - hd_end hde; omega
    have hrb_pos : 0 < rem_b je := by clear * - hd_end hde; omega
    have hrc_pos : 0 < rem_c js := by clear * - hd_start hds; omega
    rw [heq] at hrc_pos
    rcases hfull_zero je hrem_pos with h0 | h0 <;> (clear * - hrb_pos hrc_pos h0; omega)
  · intro hpos i hi
    have hrem_pos : 0 < rem0 := by clear * - hpos hrem_split; omega
    rw [heb_get i hi, hec_get i hi]
    rcases hfull_zero ⟨i, hi⟩ hrem_pos with h0 | h0
    · left; rw [h0]; simp
    · right; rw [h0]; simp
  · intro hd00_pos i hi
    rw [heb_get i hi, hec_get i hi]
    have hrem_pos : 0 < rem0 := by clear * - hd_00 hd_start hd_end hd00_pos; omega
    have hrb_le : rem_b ⟨i, hi⟩ ≤ rem_b je := hje_max ⟨i, hi⟩
    have hrc_le : rem_c ⟨i, hi⟩ ≤ rem_c js := hjs_max ⟨i, hi⟩
    have hde_eq : d_end = rem_b je := by clear * - hd_00 hd_start hd_end hd00_pos; omega
    have hds_eq : d_start = rem_c js := by clear * - hd_00 hd_start hd_end hd00_pos; omega
    have heb0_ge : rem_b je ≤ eb0 := by clear * - heb0 hrem_split hrem0_le hde_eq hds_eq; omega
    have hec0_ge : rem_c js ≤ ec0 := by clear * - hec0 hrem_split hrem0_le hde_eq hds_eq; omega
    rcases hfull_zero ⟨i, hi⟩ hrem_pos with h0 | h0
    · rw [h0]; simp only [Nat.zero_sub, zero_add]
      have h1 : rem_c ⟨i, hi⟩ - (if i = js.val then d_start else 0) ≤ rem_c js :=
        le_trans (Nat.sub_le _ _) hrc_le
      clear * - h1 hec0_ge; omega
    · rw [h0]; simp only [Nat.zero_sub, add_zero]
      have h1 : rem_b ⟨i, hi⟩ - (if i = je.val then d_end else 0) ≤ rem_b je :=
        le_trans (Nat.sub_le _ _) hrb_le
      clear * - h1 heb0_ge; omega
  · intro i hi
    have hib : i + 1 < b_cur.length := by clear * - hi hblen; omega
    have hic : i + 1 < c_in.length := by clear * - hi hclen; omega
    have hid : i < d_int.length := by clear * - hi hdil; omega
    rw [heb_get i hi, hec_get i hi]
    have hbi_le : (b_cur[i + 1]'hib).deg ≤ (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg :=
      list_pairwise_ge_getElem hbpw (Nat.succ_pos i) hib
    have hci_le : (c_in[i + 1]'hic).deg ≤ (c_in[0]'(s5_lt0_len2 hclen hM2)).deg :=
      list_pairwise_ge_getElem hcpw (Nat.succ_pos i) hic
    have hbi2 : 2 ≤ (b_cur[i + 1]'hib).deg := hb2 _ (List.getElem_mem hib)
    have hci2 : 2 ≤ (c_in[i + 1]'hic).deg := hc2 _ (List.getElem_mem hic)
    have hrb_i := hrem_b_eq ⟨i, hi⟩; dsimp only at hrb_i
    have hrc_i := hrem_c_eq ⟨i, hi⟩; dsimp only at hrc_i
    have hres := s5_diag_dom_arith
      (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg (c_in[0]'(s5_lt0_len2 hclen hM2)).deg
      (b_cur[i + 1]'hib).deg (c_in[i + 1]'hic).deg
      (d_int[i]'hid) rem0 (rem_b je) (rem_c js)
      (decide (i = je.val)) (decide (i = js.val))
      hb0 hc0 hbi2 hci2 hbi_le hci_le hrem0_le
      (hrb_i ▸ hje_max ⟨i, hi⟩) (hrc_i ▸ hjs_max ⟨i, hi⟩)
      (fun hpos => by
        rcases hfull_zero ⟨i, hi⟩ hpos with h0 | h0
        · left; rw [← hrb_i]; exact h0
        · right; rw [← hrc_i]; exact h0)
      (fun h => by
        rw [← hrb_i]; exact congrArg rem_b (Fin.ext (of_decide_eq_true h)))
      (fun h => by
        rw [← hrc_i]; exact congrArg rem_c (Fin.ext (of_decide_eq_true h)))
    dsimp only at hres
    rw [← hd_end, ← hd_start, ← hd_00, ← heb0, ← hec0, ← hrb_i, ← hrc_i] at hres
    simpa only [decide_eq_true_eq] using hres


private lemma s5_diag_all_dom {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hall : sr ≤ s5DcapAll b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have h0b : 0 < b_cur.length := by clear * - hM2 hblen; omega
  have h0c : 0 < c_in.length := by clear * - hM2 hclen; omega
  have hb_cons : b_cur = (b_cur[0]'h0b) :: b_cur.tail := by
    cases b_cur with | nil => simp at h0b | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'h0c) :: c_in.tail := by
    cases c_in with | nil => simp at h0c | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'h0b := by
    cases b_cur with | nil => simp at h0b | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'h0c := by
    cases c_in with | nil => simp at h0c | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by clear * - hi hcaps_len; omega) =
        min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2)
            ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  obtain ⟨d_int, hd_int⟩ : ∃ l, l = s5DiagPrefix (s5DiagCaps b_cur c_in) sr := ⟨_, rfl⟩
  rcases s5DiagPrefix_props (s5DiagCaps b_cur c_in) sr with ⟨hdil0, hdile, hdisum, hdifull⟩
  rw [← hd_int] at hdil0 hdisum hdifull
  have hdil : d_int.length = M - 1 := hdil0.trans hcaps_len
  have hdile' : ∀ i (hi : i < M - 1),
      d_int[i]'(hdil.symm ▸ hi) ≤
        (s5DiagCaps b_cur c_in)[i]'(by clear * - hi hcaps_len; omega) := by
    intro i hi
    have h := hdile i (by clear * - hi hcaps_len; omega)
    have heq : (s5DiagPrefix (s5DiagCaps b_cur c_in) sr)[i]'(by rw [s5DiagPrefix_length, hcaps_len]; exact hi) =
        d_int[i]'(hdil.symm ▸ hi) := by subst hd_int; rfl
    rwa [heq] at h
  obtain ⟨rem_b, hrem_b⟩ : ∃ f : Fin (M - 1) → ℕ, ∀ i : Fin (M - 1),
      f i = (b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2 -
        d_int[i.val]'(hdil.symm ▸ i.isLt) := ⟨_, fun _ => rfl⟩
  obtain ⟨rem_c, hrem_c⟩ : ∃ f : Fin (M - 1) → ℕ, ∀ i : Fin (M - 1),
      f i = (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 -
        d_int[i.val]'(hdil.symm ▸ i.isLt) := ⟨_, fun _ => rfl⟩
  rcases s5_fin_exists_max (M - 1) (by clear * - hM2; omega) rem_b with ⟨je, hje_max⟩
  rcases s5_fin_exists_max (M - 1) (by clear * - hM2; omega) rem_c with ⟨js, hjs_max⟩
  obtain ⟨rem0, hrem0⟩ : ∃ v, v = sr - d_int.sum := ⟨_, rfl⟩
  have hrem0_le : rem0 ≤ min ((b_cur[0]'h0b).deg - 3) ((c_in[0]'h0c).deg - 3) := by
    simp only [s5DcapAll, hhd_b, hhd_c] at hall
    rw [hrem0, hdisum, hcaps_sum]; clear * - hall; omega
  obtain ⟨d_end, hd_end⟩ : ∃ v, v = min rem0 (rem_b je) := ⟨_, rfl⟩
  obtain ⟨d_start, hd_start⟩ : ∃ v, v = min (rem0 - d_end) (rem_c js) := ⟨_, rfl⟩
  obtain ⟨d_00, hd_00⟩ : ∃ v, v = rem0 - d_end - d_start := ⟨_, rfl⟩
  obtain ⟨eb0, heb0⟩ : ∃ v, v = (b_cur[0]'h0b).deg - 3 - d_00 - d_start := ⟨_, rfl⟩
  obtain ⟨ec0, hec0⟩ : ∃ v, v = (c_in[0]'h0c).deg - 3 - d_00 - d_end := ⟨_, rfl⟩
  obtain ⟨eb_int, heb_int⟩ : ∃ l, l = List.ofFn (fun i : Fin (M - 1) =>
    rem_b i - (if i.val = je.val then d_end else 0)) := ⟨_, rfl⟩
  obtain ⟨ec_int, hec_int⟩ : ∃ l, l = List.ofFn (fun i : Fin (M - 1) =>
    rem_c i - (if i.val = js.val then d_start else 0)) := ⟨_, rfl⟩
  have hebl : eb_int.length = M - 1 := by rw [heb_int, List.length_ofFn]
  have hecl : ec_int.length = M - 1 := by rw [hec_int, List.length_ofFn]
  have heb_get : ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) = rem_b ⟨i, hi⟩ - (if i = je.val then d_end else 0) := by
    intro i hi; simp only [heb_int, List.getElem_ofFn]
  have hec_get : ∀ i (hi : i < M - 1),
      ec_int[i]'(hecl.symm ▸ hi) = rem_c ⟨i, hi⟩ - (if i = js.val then d_start else 0) := by
    intro i hi; simp only [hec_int, List.getElem_ofFn]
  have hrem_split : d_00 + d_start + d_end = rem0 := by
    clear * - hd_00 hd_start hd_end; omega
  have hd_tot : d_00 + d_start + d_end + d_int.sum = sr := by
    have hle : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    clear * - hrem_split hrem0 hle; omega
  have hb0_le : d_00 + d_start ≤ (b_cur[0]'h0b).deg - 3 := by
    clear * - hrem_split hrem0_le; omega
  have hc0_le : d_00 + d_end ≤ (c_in[0]'h0c).deg - 3 := by
    clear * - hrem_split hrem0_le; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) +
        eb_int[i]'(hebl.symm ▸ hi) = (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) +
        ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := by
    intro i hi
    have hib : i + 1 < b_cur.length := by clear * - hi hblen; omega
    have hic : i + 1 < c_in.length := by clear * - hi hclen; omega
    have hbi2 : 2 ≤ (b_cur[i + 1]'hib).deg := hb2 _ (List.getElem_mem hib)
    have hci2 : 2 ≤ (c_in[i + 1]'hic).deg := hc2 _ (List.getElem_mem hic)
    have hdle := hdile' i hi
    rw [hcaps_get i hi] at hdle
    rw [heb_get i hi, hec_get i hi]
    have hrb_i := hrem_b ⟨i, hi⟩; dsimp only at hrb_i
    have hrc_i := hrem_c ⟨i, hi⟩; dsimp only at hrc_i
    constructor
    · by_cases hie : i = je.val
      · have hde_le : d_end ≤ rem_b ⟨i, hi⟩ := by
          have heq : (⟨i, hi⟩ : Fin (M - 1)) = je := Fin.ext hie
          rw [heq, hd_end]; exact Nat.min_le_right _ _
        rw [if_pos hie]; clear * - hbi2 hdle hde_le hrb_i; omega
      · rw [if_neg hie]; clear * - hbi2 hdle hrb_i; omega
    · by_cases his : i = js.val
      · have hds_le : d_start ≤ rem_c ⟨i, hi⟩ := by
          have heq : (⟨i, hi⟩ : Fin (M - 1)) = js := Fin.ext his
          rw [heq, hd_start]; exact Nat.min_le_right _ _
        rw [if_pos his]; clear * - hci2 hdle hds_le hrc_i; omega
      · rw [if_neg his]; clear * - hci2 hdle hrc_i; omega
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int je.val d_end
      (by simp [hblen]) hdil hebl je.isLt
      (fun i hi => by rw [List.getElem_tail]; exact (hpt i hi).1)
    have hsp : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'h0b).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    clear * - ht hsp hd_tot hb0 hb0_le heb0 hM2; omega
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int js.val d_start
      (by simp [hclen]) hdil hecl js.isLt
      (fun i hi => by rw [List.getElem_tail]; exact (hpt i hi).2)
    have hsp : (c_in.map S5Item.deg).sum =
        (c_in[0]'h0c).deg + (c_in.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    clear * - ht hsp hd_tot hc0 hc0_le hec0 hM2; omega
  have hfull_zero : ∀ i : Fin (M - 1), 0 < rem0 → rem_b i = 0 ∨ rem_c i = 0 := by
    intro i hpos
    have hfull : (s5DiagCaps b_cur c_in).sum ≤ sr := by
      rw [hrem0, hdisum] at hpos; clear * - hpos; omega
    have hdi_eq : d_int[i.val]'(hdil.symm ▸ i.isLt) =
        min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
            ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2) := by
      have hf : d_int = s5DiagCaps b_cur c_in := hdifull hfull
      have heq : d_int[i.val]'(hdil.symm ▸ i.isLt) =
          (s5DiagCaps b_cur c_in)[i.val]'(by clear * - i hcaps_len; omega) := by
        subst hf; rfl
      rw [heq, hcaps_get i.val i.isLt]
    have hrb_i := hrem_b i; have hrc_i := hrem_c i
    clear * - hrb_i hrc_i hdi_eq; omega
  rcases s5_diag_all_dom_bounds b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      d_00 d_start d_end rem0 eb0 ec0 js je d_int eb_int ec_int hdil hebl hecl
      rem_b rem_c hrem_b hrem_c hje_max hjs_max hrem0_le hd_end hd_start hd_00 heb0 hec0
      hrem_split heb_get hec_get hfull_zero with ⟨hjs_ne_je, hfull_or, hdom_d00, hdom_all⟩
  exact ⟨d_00, d_start, d_end, js, je, d_int, eb_int, ec_int, eb0, ec0,
    hdil, hebl, hecl, hd_tot,
    by clear * - heb0 hb0 hb0_le; omega,
    by clear * - hec0 hc0 hc0_le; omega,
    hpt, hbsum, hcsum, hjs_ne_je, hfull_or, hdom_d00, hdom_all⟩


private lemma s5_desc_drop_sum_pair_le {L : List ℕ} (hpw : List.Pairwise (· ≥ ·) L)
    {a b : ℕ} (hab : a + b = L.length - 1) (hne : 1 ≤ L.length) :
    (L.drop a).sum + (L.drop b).sum ≤ L.sum + L[max a b]'(by omega) := by
  have hhalf : ∀ {u v : ℕ} (_ : u ≤ v) (_ : u + v = L.length - 1),
      (L.drop u).sum + (L.drop v).sum ≤ L.sum + L[v]'(by omega) := by
    intro u v huv huv_eq
    have hsplit : L.sum = (L.take u).sum + (L.drop u).sum := by
      rw [← List.sum_append, List.take_append_drop]
    have hv_drop : L.drop v = L[v]'(by omega) :: L.drop (v + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
    have hlen_u : (L.take u).length = u := by simp; omega
    have hlen_v1 : (L.drop (v + 1)).length = u := by simp; omega
    have hle_pt : ∀ (k : ℕ) (hk : k < u),
        (L.drop (v + 1))[k]'(by omega) ≤ (L.take u)[k]'(by omega) := by
      intro k hk
      simp only [List.getElem_drop, List.getElem_take]
      exact list_pairwise_ge_getElem hpw (by omega) (by omega)
    have hsum_le : (L.drop (v + 1)).sum ≤ (L.take u).sum := by
      have h1 : ∀ (A B : List ℕ) (_ : A.length = B.length),
          (∀ (k : ℕ) (hk : k < A.length), A[k]'hk ≤ B[k]'(by omega)) → A.sum ≤ B.sum := by
        intro A
        induction A with
        | nil => intro B h _; simp
        | cons x xs ih =>
          intro B h hpt
          cases B with
          | nil => simp at h
          | cons y ys =>
            have h0 := hpt 0 (by simp)
            simp only [List.getElem_cons_zero] at h0
            have hr := ih ys (by simp at h; omega) (fun k hk => by
              have h1 := hpt (k + 1) (by simp; omega)
              simp only [List.getElem_cons_succ] at h1; exact h1)
            simp only [List.sum_cons]; omega
      exact h1 (L.drop (v + 1)) (L.take u) (by omega) (fun k hk => hle_pt k (by omega))
    rw [hsplit, hv_drop, List.sum_cons]; omega
  rcases le_total a b with h | h
  · have hm : L[max a b]'(by omega) = L[b]'(by omega) := by congr 1; exact max_eq_right h
    rw [hm]; exact hhalf h hab
  · have hm : L[max a b]'(by omega) = L[a]'(by omega) := by congr 1; exact max_eq_left h
    rw [hm, add_comm]; exact hhalf h (by omega)


private lemma s5_desc_last_mul_le_sum {L : List ℕ} (hpw : List.Pairwise (· ≥ ·) L)
    (hne : 1 ≤ L.length) :
    L[L.length - 1]'(by omega) * L.length ≤ L.sum := by
  have hall : ∀ x ∈ L, L[L.length - 1]'(by omega) ≤ x := by
    intro x hx
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    by_cases hlt : i < L.length - 1
    · exact list_pairwise_ge_getElem hpw hlt (by omega)
    · have : i = L.length - 1 := by omega
      subst this; exact le_rfl
  have h1 := list_length_mul_le_sum (L := L) (a := L[L.length - 1]'(by omega)) hall
  rw [mul_comm]; exact h1


private lemma s5_list_sum_drop_le (L : List ℕ) (k : ℕ) : (L.drop k).sum ≤ L.sum := by
  have h : (L.take k).sum + (L.drop k).sum = L.sum := by rw [← List.sum_append, List.take_append_drop]
  omega


private lemma s5_list_sum_take_le (L : List ℕ) (k : ℕ) : (L.take k).sum ≤ L.sum := by
  have h : (L.take k).sum + (L.drop k).sum = L.sum := by rw [← List.sum_append, List.take_append_drop]
  omega


private lemma s5_1d_cross_nat {lo hi : ℕ} (hlohi : lo ≤ hi) (P Q : ℕ → Prop)
    [DecidablePred Q] (hP_lo : P lo) (hQ_hi : Q hi)
    (hnj : ∀ j, lo ≤ j → j < hi → ¬ (¬ Q j ∧ ¬ P (j + 1))) :
    ∃ l₁, lo ≤ l₁ ∧ l₁ ≤ hi ∧ P l₁ ∧ Q l₁ := by
  suffices hrec : ∀ k, lo + k ≤ hi → P (lo + k) →
      ∃ l₁, lo + k ≤ l₁ ∧ l₁ ≤ hi ∧ P l₁ ∧ Q l₁ by
    rcases hrec 0 (by omega) (by simpa using hP_lo) with ⟨l₁, h1, h2, h3, h4⟩
    exact ⟨l₁, by omega, h2, h3, h4⟩
  intro k
  induction hrem : hi - (lo + k) generalizing k with
  | zero =>
    intro hle hP
    have heq : lo + k = hi := by omega
    exact ⟨hi, by omega, le_rfl, heq ▸ hP, hQ_hi⟩
  | succ r ih =>
    intro hle hP
    by_cases hQ : Q (lo + k)
    · exact ⟨lo + k, le_rfl, hle, hP, hQ⟩
    · have hP1 : P (lo + k + 1) := by
        by_contra hbad
        exact hnj (lo + k) (by omega) (by omega) ⟨hQ, hbad⟩
      rcases ih (k + 1) (by omega) (by omega) (by simpa [Nat.add_assoc] using hP1) with
        ⟨l₁, h1, h2, h3, h4⟩
      exact ⟨l₁, by omega, h2, h3, h4⟩


private lemma s5_originA1_D0_partition_l2 {M p q t W0 E : ℕ} {L : List ℕ}
    (hM4 : 4 ≤ M) (hp3 : 3 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt : M ≤ t) (hMpq : M ≤ p + q - 2)
    (hF_eq : p + q + t = 2 * M + 1 + E)
    (hLlen : L.length = M - 1) (hLpw : List.Pairwise (· ≥ ·) L)
    (hLsum : W0 + L.sum = E)
    (hX_le : ∀ x ∈ L, x ≤ L[0]'(by omega))
    (hX_dom : L[0]'(by omega) ≤ W0 + 2)
    (hX_gt : ¬ L[0]'(by omega) ≤ (t - M) + W0) :
    ∃ l₁ l₃ x₂ : ℕ, ∃ L1 L3 : List ℕ,
      2 ≤ l₁ ∧ l₁ + 1 ≤ p ∧ 2 ≤ l₃ ∧ l₃ + 1 ≤ q ∧ l₁ + l₃ = M ∧
      L1.length = l₁ - 1 ∧ L3.length = l₃ - 1 ∧
      (L1 : Multiset ℕ) + ({x₂} : Multiset ℕ) + (L3 : Multiset ℕ) = (L : Multiset ℕ) ∧
      L1.sum ≤ (t - (M - 1)) + (p - (l₁ + 1)) ∧
      x₂ ≤ (p - (l₁ + 1)) + (q - (l₃ + 1)) ∧
      L3.sum ≤ (t - (M - 1)) + (q - (l₃ + 1)) := by
  obtain ⟨B0, hB0⟩ : ∃ b, b = t - M := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ x, x = L[0]'(by omega) := ⟨_, rfl⟩
  rw [← hX] at hX_le hX_dom hX_gt
  rw [← hB0] at hX_gt
  let x₂ := L[M - 2]'(by omega)
  let L' := L.take (M - 2)
  have hdrop : L.drop (M - 2) = [x₂] := by
    rw [List.drop_eq_getElem_cons (by omega)]
    have : L.drop (M - 2 + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [this]
  have hL_eq : L' ++ [x₂] = L := by dsimp only [L']; rw [← hdrop, List.take_append_drop]
  have hL'len : L'.length = M - 2 := by simp [L', hLlen]; omega
  have hL'pw : List.Pairwise (· ≥ ·) L' := hLpw.sublist (List.take_sublist _ _)
  have hL'sum : L'.sum + x₂ = L.sum := by
    have := congrArg List.sum hL_eq; simpa using this
  have hL'leX : ∀ x ∈ L', x ≤ X := fun x hx => hX_le x (List.mem_of_mem_take hx)
  have hx2_le_G : x₂ ≤ p + q - 2 - M := by
    have hcons : L = X :: L.tail := by
      cases L with | nil => simp at hLlen; omega | cons _ _ => exact congrArg (· :: _) hX.symm
    have htl_len : L.tail.length = M - 2 := by simp [hLlen]; omega
    have htl_ge : ∀ y ∈ L.tail, x₂ ≤ y := by
      intro y hy
      rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
      rw [List.getElem_tail]
      by_cases hlt : i + 1 < M - 2
      · exact list_pairwise_ge_getElem hLpw hlt (by omega)
      · have heq : i + 1 = M - 2 := by omega
        have : L[i + 1]'(by omega) = x₂ := by dsimp only [x₂]; congr 1
        rw [this]
    have htl_mul : (M - 2) * x₂ ≤ L.tail.sum := by
      simpa [htl_len] using list_length_mul_le_sum (L := L.tail) (a := x₂) htl_ge
    have hL_ge : X + (M - 2) * x₂ ≤ L.sum := by
      have : L.sum = X + L.tail.sum := by conv_lhs => rw [hcons]; simp
      clear * - this htl_mul; omega
    have h2x : 2 * x₂ ≤ (M - 2) * x₂ := Nat.mul_le_mul_right x₂ (by omega)
    clear * - hL_ge h2x hLsum hX_gt hB0 hF_eq hMt hMpq hM4; omega
  obtain ⟨lo', hlo'⟩ : ∃ v, v = max 2 (M + 1 - q) := ⟨_, rfl⟩
  obtain ⟨hi', hhi'⟩ : ∃ v, v = min (M - 2) (p - 1) := ⟨_, rfl⟩
  have hlo'hi' : lo' ≤ hi' := by clear * - hlo' hhi' hM4 hp3 hq3 hMpq; omega
  have hP'_lo : (L'.drop (M - 1 - lo')).sum ≤ B0 + (p - lo') := by
    by_cases h2 : M + 1 - q ≤ 2
    · have hlo2 : lo' = 2 := by clear * - hlo' h2; omega
      rw [hlo2]
      have hdr : L'.drop (M - 1 - 2) = [L'[M - 3]'(by omega)] := by
        have hidx : M - 1 - 2 = M - 3 := by omega
        rw [hidx, List.drop_eq_getElem_cons (by omega)]
        have : L'.drop (M - 3 + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [this]
      rw [hdr, List.sum_singleton]
      have hmul := s5_desc_last_mul_le_sum hL'pw (by omega)
      have hidx : L'[L'.length - 1]'(by omega) = L'[M - 3]'(by omega) := by congr 1; omega
      have hmul' : L'[M - 3]'(by omega) * (M - 2) ≤ L'.sum := by
        rw [hidx] at hmul; exact le_trans (le_of_eq (congrArg (L'[M - 3]'(by omega) * ·) hL'len.symm)) hmul
      have hle2 : L'[M - 3]'(by omega) * 2 ≤ L'.sum :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) hmul'
      have hE_le : E ≤ 2 * B0 + p - 1 := by
        clear * - hB0 hF_eq hqt hMt hM4 hp3; omega
      clear * - hle2 hL'sum hLsum hE_le hp3; omega
    · have hloq : lo' = M + 1 - q := by clear * - hlo' h2; omega
      rw [hloq]
      have h1 : (L'.drop (M - 1 - (M + 1 - q))).sum ≤ L'.sum := s5_list_sum_drop_le L' _
      have h2' : E = B0 + (p - (M + 1 - q)) := by
        clear * - hB0 hF_eq h2 hMpq hMt; omega
      clear * - h1 h2' hL'sum hLsum; omega
  have hQ'_hi : (L'.drop (hi' - 1)).sum ≤ B0 + (q - (M - hi')) := by
    by_cases hp_le : p - 1 ≤ M - 2
    · have hhip : hi' = p - 1 := by clear * - hhi' hp_le; omega
      rw [hhip]
      have h1 : (L'.drop (p - 1 - 1)).sum ≤ L'.sum := s5_list_sum_drop_le L' _
      have h2' : E = B0 + (q - (M - (p - 1))) := by
        clear * - hB0 hF_eq hp_le hMpq hMt hp3; omega
      clear * - h1 h2' hL'sum hLsum; omega
    · have hhiM : hi' = M - 2 := by clear * - hhi' hp_le; omega
      rw [hhiM]
      have hdr : L'.drop (M - 2 - 1) = [L'[M - 3]'(by omega)] := by
        have hidx : M - 2 - 1 = M - 3 := by omega
        rw [hidx, List.drop_eq_getElem_cons (by omega)]
        have : L'.drop (M - 3 + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [this]
      rw [hdr, List.sum_singleton]
      have hmul := s5_desc_last_mul_le_sum hL'pw (by omega)
      have hidx : L'[L'.length - 1]'(by omega) = L'[M - 3]'(by omega) := by congr 1; omega
      have hmul' : L'[M - 3]'(by omega) * (M - 2) ≤ L'.sum := by
        rw [hidx] at hmul; exact le_trans (le_of_eq (congrArg (L'[M - 3]'(by omega) * ·) hL'len.symm)) hmul
      have hle2 : L'[M - 3]'(by omega) * 2 ≤ L'.sum :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) hmul'
      have hE_le : E ≤ 2 * B0 + q - 1 := by
        clear * - hB0 hF_eq hpq hqt hMt hM4 hq3; omega
      have hsub : q - (M - (M - 2)) = q - 2 := by omega
      rw [hsub]; clear * - hle2 hL'sum hLsum hE_le hq3; omega
  have hnj' : ∀ j, lo' ≤ j → j < hi' →
      ¬ (¬ (L'.drop (j - 1)).sum ≤ B0 + (q - (M - j)) ∧
         ¬ (L'.drop (M - 1 - (j + 1))).sum ≤ B0 + (p - (j + 1))) := by
    intro j hlo hhi ⟨h1, h2⟩
    have hpair := s5_desc_drop_sum_pair_le hL'pw (a := j - 1) (b := M - 1 - (j + 1))
      (by clear * - hlo hhi hlo' hhi' hL'len hM4; omega) (by omega)
    obtain ⟨m, hm⟩ : ∃ v, v = max (j - 1) (M - 1 - (j + 1)) := ⟨_, rfl⟩
    have hm_lt : m < M - 2 := by clear * - hm hlo hhi hlo' hhi' hM4; omega
    have hm_eq : L'[max (j - 1) (M - 1 - (j + 1))]'(by clear * - hm hm_lt hL'len; omega) =
        L'[m]'(by omega) := by congr 1; exact hm.symm
    rw [hm_eq] at hpair
    have hm_leX : L'[m]'(by omega) ≤ X := hL'leX _ (List.getElem_mem _)
    have hcap : (B0 + (q - (M - j))) + (B0 + (p - (j + 1))) = B0 + E := by
      clear * - hB0 hlo' hhi' hF_eq hlo hhi hM4 hp3 hq3 hMt hMpq; omega
    by_cases hB0_1 : 1 ≤ B0
    · clear * - h1 h2 hpair hm_leX hcap hL'sum hLsum hX_dom hB0_1; omega
    · have hB0_0 : B0 = 0 := by clear * - hB0_1; omega
      have hLm_ge2 : 2 ≤ L'[m]'(by omega) := by
        clear * - h1 h2 hpair hcap hL'sum hLsum hX_dom hB0_0; omega
      have htake1 : (j - 1) * 2 ≤ (L'.take (j - 1)).sum := by
        have hlen : (L'.take (j - 1)).length = j - 1 := by
          simp [hL'len]; clear * - hlo hhi hlo' hhi' hM4; omega
        have hge : ∀ y ∈ L'.take (j - 1), 2 ≤ y := by
          intro y hy
          rcases List.getElem_of_mem hy with ⟨i, hi_t, rfl⟩
          rw [List.getElem_take]
          have him : i < m := by clear * - hi_t hlen hm; omega
          have := list_pairwise_ge_getElem hL'pw him (by omega)
          clear * - this hLm_ge2; omega
        simpa [hlen] using list_length_mul_le_sum (L := L'.take (j - 1)) (a := 2) hge
      have htake2 : (M - 1 - (j + 1)) * 2 ≤ (L'.take (M - 1 - (j + 1))).sum := by
        have hlen : (L'.take (M - 1 - (j + 1))).length = M - 1 - (j + 1) := by
          simp [hL'len]; clear * - hlo hhi hlo' hhi' hM4; omega
        have hge : ∀ y ∈ L'.take (M - 1 - (j + 1)), 2 ≤ y := by
          intro y hy
          rcases List.getElem_of_mem hy with ⟨i, hi_t, rfl⟩
          rw [List.getElem_take]
          have him : i < m := by clear * - hi_t hlen hm; omega
          have := list_pairwise_ge_getElem hL'pw him (by omega)
          clear * - this hLm_ge2; omega
        simpa [hlen] using list_length_mul_le_sum (L := L'.take (M - 1 - (j + 1))) (a := 2) hge
      have hsp1 : L'.sum = (L'.take (j - 1)).sum + (L'.drop (j - 1)).sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hsp2 : L'.sum = (L'.take (M - 1 - (j + 1))).sum + (L'.drop (M - 1 - (j + 1))).sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hE_ub : E ≤ M - 1 := by
        clear * - hB0 hF_eq hpq hqt hMt hB0_0; omega
      clear * - h1 h2 htake1 htake2 hsp1 hsp2 hcap hB0_0 hL'sum hLsum hE_ub hlo hhi hlo' hhi' hM4; omega
  rcases s5_1d_cross_nat hlo'hi'
      (fun j => (L'.drop (M - 1 - j)).sum ≤ B0 + (p - j))
      (fun j => (L'.drop (j - 1)).sum ≤ B0 + (q - (M - j)))
      hP'_lo hQ'_hi hnj' with ⟨l₁, hlo, hhi, hP', hQ'⟩
  have hsumX' : L'.sum + X ≤ (B0 + (p - l₁)) + (B0 + (q - (M - l₁))) + 1 := by
    have hcap : (B0 + (p - l₁)) + (B0 + (q - (M - l₁))) = B0 + E + 1 := by
      clear * - hB0 hlo' hhi' hF_eq hlo hhi hM4 hp3 hq3 hMt hMpq; omega
    clear * - hcap hL'sum hLsum hX_dom; omega
  have hs1' : l₁ - 1 + (M - l₁ - 1) = M - 2 := by
    clear * - hlo hhi hlo' hhi' hM4; omega
  have hdr1' : M - l₁ - 1 = M - 1 - l₁ := by clear * - hlo hhi hlo' hhi' hM4; omega
  rcases list_2bin_pack_ivt L' (s1 := l₁ - 1) (s3 := M - l₁ - 1)
      (C1 := B0 + (p - l₁)) (C3 := B0 + (q - (M - l₁))) (X := X)
      (by omega) hL'leX (by rwa [hdr1']) hQ' hsumX' with
    ⟨L1, L3, hl1, hl3, hms', hs1, hs3⟩
  have hms : (L1 : Multiset ℕ) + ({x₂} : Multiset ℕ) + (L3 : Multiset ℕ) = (L : Multiset ℕ) := by
    have happ : (L' : Multiset ℕ) + ({x₂} : Multiset ℕ) = (L : Multiset ℕ) := by
      rw [← hL_eq, ← Multiset.coe_add]; rfl
    rw [← happ, ← hms']; abel
  exact ⟨l₁, M - l₁, x₂, L1, L3,
    by clear * - hlo hlo'; omega, by clear * - hhi hhi' hp3; omega,
    by clear * - hhi hhi' hM4; omega, by clear * - hlo hlo' hq3; omega,
    by clear * - hlo hhi hlo' hhi' hM4; omega, hl1, hl3, hms,
    by clear * - hs1 hB0 hhi hhi' hMt hM4; omega,
    by clear * - hx2_le_G hlo hhi hlo' hhi' hMpq hM4 hp3 hq3; omega,
    by clear * - hs3 hB0 hlo hlo' hMt hM4; omega⟩


private lemma s5_originA1_D0_partition_bounds {M p q t W0 E B0 lo hi : ℕ} {L : List ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt : M ≤ t) (hMpq : M ≤ p + q - 2)
    (hF_eq : p + q + t = 2 * M + 1 + E)
    (hLlen : L.length = M - 1) (hLpw : List.Pairwise (· ≥ ·) L)
    (hLsum : W0 + L.sum = E)
    (hB0 : B0 = t - M) (hlo_def : lo = max 2 (M + 1 - q)) (hhi_def : hi = min (M - 1) p) :
    (L.drop (M - lo)).sum ≤ B0 + (p - lo) ∧
    (L.drop (hi - 1)).sum ≤ B0 + (q - (M + 1 - hi)) := by
  constructor
  · by_cases h2 : M + 1 - q ≤ 2
    · have hlo2 : lo = 2 := by clear * - hlo_def h2; omega
      rw [hlo2]
      have hdrop : L.drop (M - 2) = [L[M - 2]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega)]
        have : L.drop (M - 2 + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [this]
      rw [hdrop, List.sum_singleton]
      have hmul := s5_desc_last_mul_le_sum hLpw (by omega)
      have hidx : L[L.length - 1]'(by omega) = L[M - 2]'(by omega) := by congr 1; omega
      have hmul' : L[M - 2]'(by omega) * (M - 1) ≤ L.sum := by
        rw [hidx] at hmul; exact le_trans (le_of_eq (congrArg (L[M - 2]'(by omega) * ·) hLlen.symm)) hmul
      have hE_le : E ≤ 2 * B0 + p - 1 := by clear * - hB0 hF_eq hqt hMt hM3 hp2; omega
      have hL_le : L.sum ≤ E := by clear * - hLsum; omega
      have hle2 : L[M - 2]'(by omega) * 2 ≤ L.sum :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) hmul'
      clear * - hle2 hL_le hE_le hp2; omega
    · have hloq : lo = M + 1 - q := by clear * - hlo_def h2; omega
      rw [hloq]
      have h1 : (L.drop (M - (M + 1 - q))).sum ≤ L.sum := s5_list_sum_drop_le L _
      have h2' : E = B0 + (p - (M + 1 - q)) := by clear * - hB0 hF_eq h2 hMpq hMt; omega
      clear * - h1 h2' hLsum; omega
  · by_cases hp_le : p ≤ M - 1
    · have hhip : hi = p := by clear * - hhi_def hp_le; omega
      rw [hhip]
      have h1 : (L.drop (p - 1)).sum ≤ L.sum := s5_list_sum_drop_le L _
      have h2' : E = B0 + (q - (M + 1 - p)) := by clear * - hB0 hF_eq hp_le hMpq hMt hp2; omega
      clear * - h1 h2' hLsum; omega
    · have hhiM : hi = M - 1 := by clear * - hhi_def hp_le; omega
      rw [hhiM]
      have hdrop : L.drop (M - 1 - 1) = [L[M - 2]'(by omega)] := by
        have : M - 1 - 1 = M - 2 := by omega
        rw [this, List.drop_eq_getElem_cons (by omega)]
        have : L.drop (M - 2 + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [this]
      rw [hdrop, List.sum_singleton]
      have hmul := s5_desc_last_mul_le_sum hLpw (by omega)
      have hidx : L[L.length - 1]'(by omega) = L[M - 2]'(by omega) := by congr 1; omega
      have hmul' : L[M - 2]'(by omega) * (M - 1) ≤ L.sum := by
        rw [hidx] at hmul; exact le_trans (le_of_eq (congrArg (L[M - 2]'(by omega) * ·) hLlen.symm)) hmul
      have hE_le : E ≤ 2 * B0 + q - 1 := by clear * - hB0 hF_eq hpq hqt hMt hM3 hq3; omega
      have hL_le : L.sum ≤ E := by clear * - hLsum; omega
      have hle2 : L[M - 2]'(by omega) * 2 ≤ L.sum :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) hmul'
      have hq_sub : q - (M + 1 - (M - 1)) = q - 2 := by omega
      rw [hq_sub]; clear * - hle2 hL_le hE_le hq3; omega


private lemma s5_originA1_D0_partition {M p q t W0 E d_00 : ℕ} {L : List ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt : M ≤ t) (hMpq : M ≤ p + q - 2) (hE2 : 2 ≤ E)
    (hF_eq : p + q + t = 2 * M + 1 + E)
    (hLlen : L.length = M - 1) (hLpw : List.Pairwise (· ≥ ·) L)
    (hLsum : W0 + L.sum = E)
    (hLdom : ∀ x ∈ L, x ≤ W0 + 2)
    (hd00_dom : 0 < d_00 → ∀ x ∈ L, x ≤ W0)
    (hM3_ok : M = 3 → t = 3 → W0 = 0 → ∀ x ∈ L, x ≤ 1) :
    (∃ l₁ l₃ : ℕ, ∃ L1 L3 : List ℕ,
      2 ≤ l₁ ∧ l₁ ≤ p ∧ 2 ≤ l₃ ∧ l₃ ≤ q ∧ l₁ + l₃ = M + 1 ∧
      L1.length = l₁ - 1 ∧ L3.length = l₃ - 1 ∧
      (L1 : Multiset ℕ) + (L3 : Multiset ℕ) = (L : Multiset ℕ) ∧
      L1.sum ≤ (t - M) + (p - l₁) ∧ L3.sum ≤ (t - M) + (q - l₃)) ∨
    (d_00 = 0 ∧ ∃ l₁ l₃ x₂ : ℕ, ∃ L1 L3 : List ℕ,
      2 ≤ l₁ ∧ l₁ + 1 ≤ p ∧ 2 ≤ l₃ ∧ l₃ + 1 ≤ q ∧ l₁ + l₃ = M ∧
      L1.length = l₁ - 1 ∧ L3.length = l₃ - 1 ∧
      (L1 : Multiset ℕ) + ({x₂} : Multiset ℕ) + (L3 : Multiset ℕ) = (L : Multiset ℕ) ∧
      L1.sum ≤ (t - (M - 1)) + (p - (l₁ + 1)) ∧
      x₂ ≤ (p - (l₁ + 1)) + (q - (l₃ + 1)) ∧
      L3.sum ≤ (t - (M - 1)) + (q - (l₃ + 1))) := by
  have _ := hE2
  obtain ⟨B0, hB0⟩ : ∃ b, b = t - M := ⟨_, rfl⟩
  obtain ⟨lo, hlo_def⟩ : ∃ v, v = max 2 (M + 1 - q) := ⟨_, rfl⟩
  obtain ⟨hi, hhi_def⟩ : ∃ v, v = min (M - 1) p := ⟨_, rfl⟩
  have hlohi : lo ≤ hi := by clear * - hlo_def hhi_def hM3 hp2 hq3 hMpq; omega
  have hX_le : ∀ x ∈ L, x ≤ L[0]'(by omega) := fun x hx => by
    rcases List.getElem_of_mem hx with ⟨i, hi', rfl⟩
    by_cases hi0 : i = 0
    · subst hi0; exact le_rfl
    · exact list_pairwise_ge_getElem hLpw (by omega) hi'
  obtain ⟨X, hX_def⟩ : ∃ x, x = L[0]'(by omega) := ⟨_, rfl⟩
  have hX_dom : X ≤ W0 + 2 := hX_def ▸ hLdom (L[0]'(by omega)) (List.getElem_mem _)
  rcases s5_originA1_D0_partition_bounds hM3 hp2 hpq hq3 hqt hMt hMpq hF_eq hLlen hLpw hLsum
      hB0 hlo_def hhi_def with ⟨hP_lo, hQ_hi⟩
  by_cases hX_ok : X ≤ B0 + W0
  · have hnj : ∀ j, lo ≤ j → j < hi →
        ¬ (¬ (L.drop (j - 1)).sum ≤ B0 + (q - (M + 1 - j)) ∧
           ¬ (L.drop (M - (j + 1))).sum ≤ B0 + (p - (j + 1))) := by
      intro j hlo hhi ⟨h1, h2⟩
      have hpair := s5_desc_drop_sum_pair_le hLpw (a := j - 1) (b := M - (j + 1))
        (by clear * - hlo hhi hlo_def hhi_def hLlen hM3; omega) (by omega)
      have hmax_le : L[max (j - 1) (M - (j + 1))]'(by clear * - hlo hhi hlo_def hhi_def hLlen hM3; omega) ≤ X :=
        hX_def ▸ hX_le _ (List.getElem_mem _)
      have hcap : (B0 + (q - (M + 1 - j))) + (B0 + (p - (j + 1))) = B0 + E - 1 := by
        clear * - hB0 hlo_def hhi_def hF_eq hlo hhi hM3 hp2 hq3 hMt hMpq; omega
      clear * - h1 h2 hpair hmax_le hcap hLsum hX_ok; omega
    rcases s5_1d_cross_nat hlohi
        (fun j => (L.drop (M - j)).sum ≤ B0 + (p - j))
        (fun j => (L.drop (j - 1)).sum ≤ B0 + (q - (M + 1 - j)))
        hP_lo hQ_hi hnj with ⟨l₁, hlo, hhi, hP, hQ⟩
    have hsumX : L.sum + X ≤ (B0 + (p - l₁)) + (B0 + (q - (M + 1 - l₁))) + 1 := by
      have hcap : (B0 + (p - l₁)) + (B0 + (q - (M + 1 - l₁))) = B0 + E := by
        clear * - hB0 hlo_def hhi_def hF_eq hlo hhi hM3 hp2 hq3 hMt hMpq; omega
      clear * - hcap hLsum hX_ok; omega
    have hs1 : l₁ - 1 + ((M + 1 - l₁) - 1) = M - 1 := by
      clear * - hlo hhi hlo_def hhi_def hM3; omega
    have hdrop1 : (M + 1 - l₁) - 1 = M - l₁ := by
      clear * - hlo hhi hlo_def hhi_def hM3; omega
    rcases list_2bin_pack_ivt L (s1 := l₁ - 1) (s3 := (M + 1 - l₁) - 1)
        (C1 := B0 + (p - l₁)) (C3 := B0 + (q - (M + 1 - l₁))) (X := X)
        (by omega) (fun x hx => hX_def ▸ hX_le x hx) (by rwa [hdrop1]) hQ hsumX with
      ⟨L1, L3, hl1, hl3, hms, hL1s, hL3s⟩
    left
    refine ⟨l₁, M + 1 - l₁, L1, L3,
      by clear * - hlo hlo_def; omega, by clear * - hhi hhi_def; omega,
      by clear * - hhi hhi_def hM3; omega, by clear * - hlo hlo_def hq3; omega,
      by clear * - hlo hhi hlo_def hhi_def hM3; omega, hl1, hl3, hms,
      by rw [← hB0]; exact hL1s, by rw [← hB0]; exact hL3s⟩
  · have hd00_0 : d_00 = 0 := by
      by_contra hne
      have := hX_def ▸ hd00_dom (by omega) (L[0]'(by omega)) (List.getElem_mem _)
      clear * - this hX_ok; omega
    have hB0_le1 : B0 ≤ 1 := by clear * - hX_ok hX_dom; omega
    by_cases hM3_eq : M = 3
    · have h0L : 0 < L.length := by clear * - hLlen hM3_eq; omega
      have h1L : 1 < L.length := by clear * - hLlen hM3_eq; omega
      obtain ⟨a0, ha0⟩ : ∃ x, x = L[0]'h0L := ⟨_, rfl⟩
      obtain ⟨a1, ha1⟩ : ∃ x, x = L[1]'h1L := ⟨_, rfl⟩
      have hL_eq : L = [a0, a1] := List.ext_getElem (by rw [hLlen, hM3_eq]; rfl)
        (fun i hi _ => by
          cases i with
          | zero => exact ha0.symm
          | succ j =>
            cases j with
            | zero => exact ha1.symm
            | succ k => exfalso; clear * - hi hLlen hM3_eq; omega)
      have hLsum2 : W0 + (a0 + a1) = E := by
        have h1 : L.sum = a0 + a1 := by rw [hL_eq]; simp
        clear * - h1 hLsum; omega
      have hX_a0 : X = a0 := hX_def.trans ha0.symm
      have hlo2 : lo = 2 := by clear * - hlo_def hM3_eq hq3; omega
      have ha1_le : a1 ≤ B0 + (p - 2) := by
        have h1 : (L.drop (M - lo)).sum = a1 := by rw [hM3_eq, hlo2, hL_eq]; simp
        rw [← h1, ← hlo2]; exact hP_lo
      have ha0_le : a0 ≤ B0 + (q - 2) := by
        by_cases hp2_eq : p = 2
        · clear * - hB0 hF_eq hM3_eq hp2_eq hLsum2 hMt hq3; omega
        · by_cases ht3 : t = 3
          · by_cases hW0 : W0 = 0
            · have ha0_mem : a0 ∈ L := ha0 ▸ List.getElem_mem h0L
              have hbound := hM3_ok hM3_eq ht3 hW0 a0 ha0_mem
              clear * - hB0 hbound hq3 hqt ht3; omega
            · clear * - hB0 hF_eq hM3_eq hp2 hp2_eq hpq hq3 hqt ht3 hLsum2 hW0; omega
          · have hB0_1 : B0 = 1 := by clear * - hB0 hB0_le1 hM3_eq ht3 hMt; omega
            clear * - hB0 hF_eq hM3_eq hp2_eq hpq hq3 hqt hB0_1 hLsum2 hX_a0 hX_ok hX_dom; omega
      left
      refine ⟨2, 2, [a1], [a0], le_rfl, hp2, le_rfl, by clear * - hq3; omega,
        by clear * - hM3_eq; omega, rfl, rfl, ?_,
        by rw [← hB0]; simpa using ha1_le, by rw [← hB0]; simpa using ha0_le⟩
      rw [hL_eq]
      simp only [← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add, Multiset.zero_add,
        Multiset.cons_swap]
    · by_cases hp2_eq : p = 2
      · have hlo2 : lo = 2 := by clear * - hlo_def hMpq hp2_eq; omega
        have hm2L : M - 2 < L.length := by clear * - hLlen hM3; omega
        have hdrop : L.drop (M - 2) = [L[M - 2]'hm2L] := by
          rw [List.drop_eq_getElem_cons hm2L]
          have hnil : L.drop (M - 2 + 1) = [] := List.drop_eq_nil_of_le (by clear * - hLlen hM3; omega)
          rw [hnil]
        have hL1_le : L[M - 2]'hm2L ≤ B0 + (2 - 2) := by
          simpa [hlo2, hp2_eq, hdrop] using hP_lo
        have hL3_le : (L.take (M - 2)).sum ≤ B0 + (q - (M - 1)) := by
          have h1 : (L.take (M - 2)).sum ≤ L.sum := s5_list_sum_take_le L _
          clear * - hB0 h1 hLsum hF_eq hp2_eq hMpq hM3 hMt; omega
        have hms : ([L[M - 2]'hm2L] : Multiset ℕ) + (L.take (M - 2) : Multiset ℕ) =
            (L : Multiset ℕ) := by
          have happ : L.take (M - 2) ++ [L[M - 2]'hm2L] = L := by
            rw [← hdrop, List.take_append_drop]
          conv_rhs => rw [← happ]
          rw [← Multiset.coe_add]
          exact Multiset.coe_eq_coe.mpr List.perm_append_comm
        left
        refine ⟨2, M - 1, [L[M - 2]'hm2L], L.take (M - 2), le_rfl, by clear * - hp2; omega,
          by clear * - hM3; omega, by clear * - hMpq hp2_eq hM3; omega, by clear * - hM3; omega,
          rfl, by rw [List.length_take, hLlen]; clear * - hM3; omega, hms,
          by rw [← hB0]; simpa [hp2_eq] using hL1_le, by rw [← hB0]; exact hL3_le⟩
      · right
        exact ⟨hd00_0, s5_originA1_D0_partition_l2 (by clear * - hM3 hM3_eq; omega)
          (by clear * - hp2 hp2_eq; omega) hpq hq3 hqt hMt hMpq
          hF_eq hLlen hLpw hLsum hX_le (hX_def ▸ hX_dom) (by rw [← hX_def, ← hB0]; exact hX_ok)⟩



private lemma s5_sort_desc (L : List ℕ) :
    ∃ S : List ℕ, S.Perm L ∧ List.Pairwise (· ≥ ·) S := by
  let A := (L : Multiset ℕ).sort (· ≤ ·)
  have hA_coe : (A : Multiset ℕ) = (L : Multiset ℕ) := Multiset.sort_eq (L : Multiset ℕ) (· ≤ ·)
  have hA_pw : A.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  refine ⟨A.reverse, ?_, ?_⟩
  · exact Multiset.coe_eq_coe.mp (by rw [Multiset.coe_reverse, hA_coe])
  · exact List.pairwise_reverse.mpr hA_pw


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


private lemma s5e1_list_foldr_max_ge :
    ∀ (L : List ℕ), (∀ x ∈ L, x ≤ L.foldr max 0) ∧ (L = [] ∨ L.foldr max 0 ∈ L)
  | [] => ⟨by simp, Or.inl rfl⟩
  | a :: rest => by
    rcases s5e1_list_foldr_max_ge rest with ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, Or.inr ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hxr
      · simp
      · exact le_trans (h1 x hxr) (le_max_right _ _)
    · simp only [List.foldr_cons]
      by_cases h : a ≥ rest.foldr max 0
      · rw [max_eq_left h]; simp
      · rw [max_eq_right (le_of_not_ge h)]
        rcases h2 with rfl | hm
        · simp at h
        · exact List.mem_cons_of_mem _ hm


private lemma s5e1_list_cap_alloc (caps : List ℕ) (s : ℕ) (hs : s ≤ caps.sum) :
    ∃ (d : List ℕ) (_ : d.length = caps.length),
      (∀ i (hi : i < caps.length), d[i]'(by omega) ≤ caps[i]'hi) ∧
      d.sum = s := by
  rcases s5DiagPrefix_props caps s with ⟨hl, hle, hsum, _⟩
  exact ⟨s5DiagPrefix caps s, hl, fun i hi => hle i hi, hsum.trans (Nat.min_eq_left hs)⟩


private lemma s5e1_list_set_ms {α : Type*} :
    ∀ (L : List α) (i : ℕ) (hi : i < L.length) (x : α),
      ((L.set i x : List α) : Multiset α) + {L[i]'hi} = (L : Multiset α) + {x}
  | [], _, hi, _ => by simp at hi
  | a :: r, 0, _, x => by
    simp only [List.set_cons_zero, List.getElem_cons_zero]
    change (x ::ₘ (r : Multiset α)) + {a} = (a ::ₘ (r : Multiset α)) + {x}
    rw [add_comm, Multiset.singleton_add, add_comm (a ::ₘ (r : Multiset α)), Multiset.singleton_add]
    exact Multiset.cons_swap a x r
  | a :: r, i + 1, hi, x => by
    have ih := s5e1_list_set_ms r i (by simp at hi; omega) x
    simp only [List.set_cons_succ, List.getElem_cons_succ]
    change (a ::ₘ ((r.set i x : List α) : Multiset α)) + {r[i]'(by simp at hi; omega)} =
      (a ::ₘ (r : Multiset α)) + {x}
    rw [Multiset.cons_add, Multiset.cons_add, ih]


private lemma s5e1_diag_path_ends_all {M : ℕ} (b_cur c_in : List S5Item) (sr : ℕ)
    (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hall : sr ≤ s5DcapAll b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      (d_00 = 0 ∨ (d_start = 0 ∧ d_end = 0)) ∧
      (sr ≤ s5DcapAll b_cur c_in → d_start = 0 ∧ d_end = 0) ∧
      (sr ≤ s5DcapInt b_cur c_in → d_00 = 0) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (d_00 = 0 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have hb_cons : b_cur = (b_cur[0]'(s5_lt0_len2 hblen hM2)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(s5_lt0_len2 hclen hM2)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len2 hblen hM2) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len2 hclen hM2) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  let d_int := s5DiagPrefix (s5DiagCaps b_cur c_in) sr
  rcases s5DiagPrefix_props (s5DiagCaps b_cur c_in) sr with ⟨hdil0, hdile, hdisum0, _⟩
  have hdil : d_int.length = M - 1 := hdil0.trans hcaps_len
  have hdisum : d_int.sum = min sr (s5DcapInt b_cur c_in) := hdisum0.trans (by rw [hcaps_sum])
  let d_00 := sr - d_int.sum
  let eb0 := (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg - 3 - d_00
  let ec0 := (c_in[0]'(s5_lt0_len2 hclen hM2)).deg - 3 - d_00
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2 - d_int[i.val]'(by omega))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 - d_int[i.val]'(by omega))
  have hd00_le : d_00 ≤ min ((b_cur[0]'(s5_lt0_len2 hblen hM2)).deg - 3) ((c_in[0]'(s5_lt0_len2 hclen hM2)).deg - 3) := by
    simp only [s5DcapAll, hhd_b, hhd_c] at hall
    dsimp only [d_00]; rw [hdisum]; clear * - hall; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + eb_int[i]'(by simp [eb_int]; omega) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(by omega) + (if i = 0 then 0 else 0) + ec_int[i]'(by simp [ec_int]; omega) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    have hdle : d_int[i]'(by omega) ≤ (s5DiagCaps b_cur c_in)[i]'(by omega) := hdile i (by omega)
    rw [hcaps_get i hi] at hdle
    simp only [eb_int, ec_int, List.getElem_ofFn, ite_self, add_zero]
    constructor <;> (clear * - hbi2 hci2 hdle; omega)
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int 0 0
      (by simp [hblen]) hdil (by simp [eb_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp : (b_cur.map S5Item.deg).sum =
        (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg + (b_cur.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hb_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_le : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    dsimp only [eb0, d_00] at *; clear * - ht hsp hds_le hb0 hd00_le hM2; omega
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int 0 0
      (by simp [hclen]) hdil (by simp [ec_int]) (by omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp : (c_in.map S5Item.deg).sum =
        (c_in[0]'(s5_lt0_len2 hclen hM2)).deg + (c_in.tail.map S5Item.deg).sum := by
      conv_lhs => rw [hc_cons]
      simp only [List.map_cons, List.sum_cons]
    have hds_le : d_int.sum ≤ sr := by rw [hdisum]; exact Nat.min_le_left _ _
    dsimp only [ec0, d_00] at *; clear * - ht hsp hds_le hc0 hd00_le hM2; omega
  refine ⟨d_00, 0, 0, ⟨0, by omega⟩, ⟨0, by omega⟩, d_int, eb_int, ec_int, eb0, ec0,
    hdil, by simp [eb_int], by simp [ec_int], Or.inr ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩,
    fun hint => by dsimp only [d_00]; rw [hdisum, Nat.min_eq_left hint]; omega,
    by dsimp only [d_00]; rw [hdisum]; omega,
    by dsimp only [eb0]; clear * - hb0 hd00_le; omega,
    by dsimp only [ec0]; clear * - hc0 hd00_le; omega,
    fun i hi => hpt i hi, hbsum, hcsum, fun h _ => by omega, ?_⟩
  intro hd00_0 i hi
  simp only [eb_int, ec_int, List.getElem_ofFn]
  have hbi_le : (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ≤ (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ≤ (c_in[0]'(s5_lt0_len2 hclen hM2)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  dsimp only [eb0, ec0]; rw [hd00_0]; clear * - hbi_le hci_le hb0 hc0; omega


private lemma s5e1_diag_path_ends_over_dom {M ks ke d_start d_end : ℕ}
    (b_cur c_in : List S5Item) (hM2 : 2 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hks : ks < M - 1) (hke : ke < M - 1)
    (hds_le : d_start ≤ (b_cur[0]'(by omega)).deg - 3 ∧
      d_start ≤ (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg)
    (hde_le : d_end ≤ (c_in[0]'(by omega)).deg - 3 ∧
      d_end ≤ (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg)
    (i : ℕ) (hi : i < M - 1) :
    ((b_cur[i + 1]'(by omega)).deg - 2 -
      min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) -
      if i = ke then d_end else 0) +
    ((c_in[i + 1]'(by omega)).deg - 2 -
      min ((b_cur[i + 1]'(by omega)).deg - 2) ((c_in[i + 1]'(by omega)).deg - 2) -
      if i = ks then d_start else 0) ≤
    ((b_cur[0]'(by omega)).deg - 3 - d_start) + ((c_in[0]'(by omega)).deg - 3 - d_end) + 2 := by
  have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
  have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
  have hbi_le : (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ≤ (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hci_le : (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ≤ (c_in[0]'(s5_lt0_len2 hclen hM2)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  have hbks2 : 2 ≤ (b_cur[ks + 1]'(by omega)).deg := hb2 _ (List.getElem_mem _)
  have hcke2 : 2 ≤ (c_in[ke + 1]'(by omega)).deg := hc2 _ (List.getElem_mem _)
  have hbke_le : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[0]'(s5_lt0_len2 hblen hM2)).deg :=
    list_pairwise_ge_getElem hbpw (by omega) (by omega)
  have hcks_le : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[0]'(s5_lt0_len2 hclen hM2)).deg :=
    list_pairwise_ge_getElem hcpw (by omega) (by omega)
  by_cases hbc : (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg
  · by_cases hds0 : d_start = 0
    · rw [hds0]; clear * - hbi_le hci2 hbc hb0 hc0 hde_le; omega
    · by_cases hik : i < ks
      · have hcks_le_ci : (c_in[ks + 1]'(by omega)).deg ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        clear * - hbi_le hcks_le_ci hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0; omega
      · have hbi_le_ks : (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ≤ (b_cur[ks + 1]'(by omega)).deg := by
          by_cases heq : ks = i
          · subst heq; exact le_rfl
          · exact list_pairwise_ge_getElem hbpw (by omega) (by omega)
        by_cases hde0 : d_end = 0
        · rw [hde0]; clear * - hbi_le_ks hcks_le hbi2 hci2 hbc hb0 hc0 hds_le hds0; omega
        · clear * - hbi_le_ks hcks_le hbke_le hcke2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
  · by_cases hde0 : d_end = 0
    · rw [hde0]; clear * - hci_le hbi2 hbc hb0 hc0 hds_le; omega
    · by_cases hki : ke < i
      · have hci_le_cke : (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ≤ (c_in[ke + 1]'(by omega)).deg :=
          list_pairwise_ge_getElem hcpw (by omega) (by omega)
        by_cases hds0 : d_start = 0
        · rw [hds0]; clear * - hbke_le hci_le_cke hbi2 hci2 hbc hb0 hc0 hde_le hde0; omega
        · clear * - hbke_le hcks_le hci_le_cke hbks2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hds0 hde0; omega
      · have hbke_le_i : (b_cur[ke + 1]'(by omega)).deg ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := by
          by_cases heq : i = ke
          · subst heq; exact le_rfl
          · exact list_pairwise_ge_getElem hbpw (by omega) (by omega)
        clear * - hci_le hbke_le_i hcke2 hbi2 hci2 hbc hb0 hc0 hds_le hde_le hde0; omega


private def s5LexItems (a b : S5Item) : Prop :=
  a.deg > b.deg ∨ (a.deg = b.deg ∧ a.dF ≥ b.dF)


private lemma s5DcapAll_add_one_eq {M : ℕ} (b c : List S5Item) (hM1 : 1 ≤ M)
    (hb : b.length = M) (hc : c.length = M)
    (hb0 : 3 ≤ (b[0]'(by omega)).deg) (hc0 : 3 ≤ ((c)[0]'(by omega)).deg) :
    s5DcapAll b c + 1 =
      (((b.map (fun it : S5Item => it.deg - 2)).zip (c.map (fun it : S5Item => it.deg - 2))).map
        (fun p => min p.1 p.2)).sum := by
  cases b with
  | nil => simp at hb; omega
  | cons b0 btl =>
    cases c with
    | nil => simp at hc; omega
    | cons c0 ctl =>
      simp only [s5DcapAll, s5DcapInt, List.headD_cons, List.tail_cons,
        List.map_cons, List.zip_cons_cons, List.sum_cons]
      have hzip : ((btl.map (fun it => it.deg - 2)).zip (ctl.map (fun it => it.deg - 2))).map
            (fun p => min p.1 p.2) =
          (btl.zip ctl).map (fun p => min (p.1.deg - 2) (p.2.deg - 2)) := by
        clear * -
        induction btl generalizing ctl with
        | nil => simp
        | cons x xs ih =>
          cases ctl with
          | nil => simp
          | cons y ys => simp [ih ys]
      rw [hzip]
      simp only [List.getElem_cons_zero] at hb0 hc0
      omega


private lemma s5e1_map_deg_sum_cons (L : List S5Item) (hpos : 0 < L.length) :
    (L.map S5Item.deg).sum = (L[0]'hpos).deg + (L.tail.map S5Item.deg).sum := by
  cases L with
  | nil => simp at hpos
  | cons a r => simp


private lemma s5e1_diag_M3_Azero (b0 b1 b2 c0 c1 c2 : S5Item) {sr b₁ c₁ d1 d2 rB1 rB2 rem : ℕ}
    (hb0_3 : 3 ≤ b0.deg) (hc0_3 : 3 ≤ c0.deg) (_hb1_2 : 2 ≤ b1.deg) (_hb2_2 : 2 ≤ b2.deg)
    (_hc1_2 : 2 ≤ c1.deg) (hc2_2 : 2 ≤ c2.deg)
    (hcpw : (c0.deg ≥ c1.deg ∧ c0.deg ≥ c2.deg) ∧ c1.deg ≥ c2.deg)
    (hsum1 : b0.deg + (b1.deg + b2.deg) = 7 + sr + c₁)
    (hsum2 : b0.deg + (b1.deg + b2.deg) + b₁ = c0.deg + (c1.deg + c2.deg) + c₁)
    (hsrb : sr ≤ b₁) (hsrc : sr ≤ c₁)
    (hb1_eq : b1.deg = 2 + d1) (hc1_eq : c1.deg = 2 + d1 + rB1)
    (hb2_eq : b2.deg = 2 + d2) (hc2_eq : c2.deg = 2 + d2 + rB2)
    (hrem : rem = sr - d1 - d2) (hd12_le : d1 + d2 ≤ sr)
    (hend : d1 + d2 + (min (b0.deg - 3) (max rB1 rB2) + min (c0.deg - 3) 0) < sr) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin 2)
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = 2) (_ : eb_int.length = 2) (_ : ec_int.length = 2),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = ([b0, b1, b2][0]'(by simp)).deg ∧
      3 + d_00 + d_end + ec0 = ([c0, c1, c2][0]'(by simp)).deg ∧
      (∀ i (hi : i < 2),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          ([b0, b1, b2][i + 1]'(by simp; omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          ([c0, c1, c2][i + 1]'(by simp; omega)).deg) ∧
      eb0 + eb_int.sum + 7 + sr = ([b0, b1, b2].map S5Item.deg).sum ∧
      ec0 + ec_int.sum + 7 + sr = ([c0, c1, c2].map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < 2), eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  have hb0_eq : b0.deg - 3 = rem + c₁ := by clear * - hb1_eq hb2_eq hrem hd12_le hsum1 hb0_3; omega
  have hc0_eq : c0.deg - 3 + rB1 + rB2 = rem + b₁ := by
    clear * - hc1_eq hc2_eq hrem hd12_le hsum1 hsum2 hc0_3; omega
  have hmax_lt : max rB1 rB2 < rem := by clear * - hend hb0_eq hrem hd12_le; omega
  have hmin_le_b1 : min rB1 rB2 ≤ b₁ := by
    have hc2_le : c2.deg - 2 ≤ b₁ := by clear * - hsum1 hsum2 hsrb hcpw hc0_3 hc2_2; omega
    clear * - hc2_eq hc2_le; omega
  have hrem_le_sr : rem ≤ sr := by clear * - hrem; omega
  by_cases hge : rB1 ≥ rB2
  · obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB1 := ⟨_, rfl⟩
    obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB1 := ⟨_, rfl⟩
    obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 := ⟨_, rfl⟩
    have hcore : d00 + rB1 = rem ∧ 3 + d00 + rB1 + eb0 = b0.deg ∧ 3 + d00 + ec0 = c0.deg ∧
        rB2 ≤ eb0 + ec0 := by
      clear * - hge hmax_lt hmin_le_b1 hrem_le_sr hsrc hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
    refine ⟨d00, rB1, 0, ⟨0, by decide⟩, ⟨0, by decide⟩, [d1, d2], [0, 0], [0, rB2], eb0, ec0,
      rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
    · simp only [List.getElem_cons_zero]; exact hcore.2.1
    · simp only [List.getElem_cons_zero, add_zero]; exact hcore.2.2.1
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ↓reduceIte, one_ne_zero, add_zero];
         clear * - hb1_eq hc1_eq hb2_eq hc2_eq; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hb1_eq hb2_eq hrem hd12_le; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hc1_eq hc2_eq hrem hd12_le; omega
    · intro _ h; omega
    · intro _ i hi; interval_cases i <;> exact Or.inl rfl
    · intro _ i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)
  · obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB2 := ⟨_, rfl⟩
    obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB2 := ⟨_, rfl⟩
    obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 := ⟨_, rfl⟩
    have hcore : d00 + rB2 = rem ∧ 3 + d00 + rB2 + eb0 = b0.deg ∧ 3 + d00 + ec0 = c0.deg ∧
        rB1 ≤ eb0 + ec0 := by
      clear * - hge hmax_lt hmin_le_b1 hrem_le_sr hsrc hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
    refine ⟨d00, rB2, 0, ⟨1, by decide⟩, ⟨0, by decide⟩, [d1, d2], [0, 0], [rB1, 0], eb0, ec0,
      rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
    · simp only [List.getElem_cons_zero]; exact hcore.2.1
    · simp only [List.getElem_cons_zero, add_zero]; exact hcore.2.2.1
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, ↓reduceIte, zero_ne_one, one_ne_zero, add_zero];
         clear * - hb1_eq hc1_eq hb2_eq hc2_eq; omega)
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hb1_eq hb2_eq hrem hd12_le; omega
    · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
      clear * - hcore hc1_eq hc2_eq hrem hd12_le; omega
    · intro _ h; omega
    · intro _ i hi; interval_cases i <;> exact Or.inl rfl
    · intro _ i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)
    · intro i hi; interval_cases i <;>
        (simp only [List.getElem_cons_zero, List.getElem_cons_succ, zero_add]; clear * - hcore; omega)


private lemma s5_diag_M3_over (b_cur c_in : List S5Item) {sr b₁ c₁ : ℕ}
    (hblen : b_cur.length = 3) (hclen : c_in.length = 3)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = 7 + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrb : sr ≤ b₁) (hsrc : sr ≤ c₁)
    (hall : s5DcapAll b_cur c_in < sr)
    (hend : s5DcapInt b_cur c_in + s5EndCap b_cur c_in < sr) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin 2)
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = 2) (_ : eb_int.length = 2) (_ : ec_int.length = 2),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < 2),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum + 7 + sr = (b_cur.map S5Item.deg).sum ∧
      ec0 + ec_int.sum + 7 + sr = (c_in.map S5Item.deg).sum ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < 2), eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < 2), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) := by
  rcases List.length_eq_three.mp hblen with ⟨b0, b1, b2, rfl⟩
  rcases List.length_eq_three.mp hclen with ⟨c0, c1, c2, rfl⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at hbpw hcpw
  have hb0_3 : 3 ≤ b0.deg := hb0
  have hc0_3 : 3 ≤ c0.deg := hc0
  have hb1_2 : 2 ≤ b1.deg := hb2 b1 (by simp)
  have hb2_2 : 2 ≤ b2.deg := hb2 b2 (by simp)
  have hc1_2 : 2 ≤ c1.deg := hc2 c1 (by simp)
  have hc2_2 : 2 ≤ c2.deg := hc2 c2 (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1 hsum2
  simp only [s5DcapAll, s5DcapInt, s5EndCap, List.headD_cons, List.tail_cons,
    List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.foldr_cons, List.foldr_nil, add_zero] at hall hend
  obtain ⟨d1, hd1⟩ : ∃ x, x = min (b1.deg - 2) (c1.deg - 2) := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ x, x = min (b2.deg - 2) (c2.deg - 2) := ⟨_, rfl⟩
  obtain ⟨rA1, hrA1⟩ : ∃ x, x = b1.deg - 2 - d1 := ⟨_, rfl⟩
  obtain ⟨rB1, hrB1⟩ : ∃ x, x = c1.deg - 2 - d1 := ⟨_, rfl⟩
  obtain ⟨rA2, hrA2⟩ : ∃ x, x = b2.deg - 2 - d2 := ⟨_, rfl⟩
  obtain ⟨rB2, hrB2⟩ : ∃ x, x = c2.deg - 2 - d2 := ⟨_, rfl⟩
  obtain ⟨rem, hrem⟩ : ∃ x, x = sr - d1 - d2 := ⟨_, rfl⟩
  have h1_lin : b1.deg = 2 + d1 + rA1 ∧ c1.deg = 2 + d1 + rB1 ∧ (rA1 = 0 ∨ rB1 = 0) ∧
      c1.deg - b1.deg = rB1 ∧ b1.deg - c1.deg = rA1 := by
    clear * - hd1 hrA1 hrB1 hb1_2 hc1_2; omega
  have h2_lin : b2.deg = 2 + d2 + rA2 ∧ c2.deg = 2 + d2 + rB2 ∧ (rA2 = 0 ∨ rB2 = 0) ∧
      c2.deg - b2.deg = rB2 ∧ b2.deg - c2.deg = rA2 := by
    clear * - hd2 hrA2 hrB2 hb2_2 hc2_2; omega
  rw [← hd1, ← hd2] at hall hend
  rw [h1_lin.2.2.2.1, h2_lin.2.2.2.1, h1_lin.2.2.2.2, h2_lin.2.2.2.2] at hend
  have hd12_le : d1 + d2 ≤ sr := by clear * - hall; omega
  have hmax0_rB : max rB1 (max rB2 0) = max rB1 rB2 := by omega
  have hmax0_rA : max rA1 (max rA2 0) = max rA1 rA2 := by omega
  rw [hmax0_rB, hmax0_rA] at hend
  by_cases hA_zero : rA1 = 0 ∧ rA2 = 0
  · exact s5e1_diag_M3_Azero b0 b1 b2 c0 c1 c2 hb0_3 hc0_3 hb1_2 hb2_2 hc1_2 hc2_2
      ⟨hcpw.1, hcpw.2.1⟩ hsum1 hsum2 hsrb hsrc (by clear * - h1_lin hA_zero; omega) h1_lin.2.1
      (by clear * - h2_lin hA_zero; omega) h2_lin.2.1 hrem hd12_le
      (by rw [hA_zero.1, hA_zero.2, max_self] at hend; exact hend)
  · by_cases hB_zero : rB1 = 0 ∧ rB2 = 0
    · have hsum1' : c0.deg + (c1.deg + c2.deg) = 7 + sr + b₁ := by clear * - hsum1 hsum2; omega
      have hsum2' : c0.deg + (c1.deg + c2.deg) + c₁ = b0.deg + (b1.deg + b2.deg) + b₁ := by clear * - hsum2; omega
      have hend' : d1 + d2 + (min (c0.deg - 3) (max rA1 rA2) + min (b0.deg - 3) 0) < sr := by
        rw [hB_zero.1, hB_zero.2, max_self] at hend; clear * - hend; omega
      rcases s5e1_diag_M3_Azero c0 c1 c2 b0 b1 b2 hc0_3 hb0_3 hc1_2 hc2_2 hb1_2 hb2_2
        ⟨hbpw.1, hbpw.2.1⟩ hsum1' hsum2' hsrc hsrb (by clear * - h1_lin hB_zero; omega) h1_lin.1
        (by clear * - h2_lin hB_zero; omega) h2_lin.1 hrem hd12_le hend' with
        ⟨d00, de, ds, je, js, di, eci, ebi, ec0, eb0, hdl, hecl, hebl, htot, hc0e, hb0e, hpt,
         hcs, hbs, hne, hfull, hdom0, hdom⟩
      exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl,
        by omega, hb0e, hc0e, fun i hi => ⟨(hpt i hi).2, (hpt i hi).1⟩, hbs, hcs,
        fun h1 h2 => (hne h2 h1).symm, fun h i hi => (hfull (by omega) i hi).symm,
        fun h i hi => by have := hdom0 h i hi; omega, fun i hi => by have := hdom i hi; omega⟩
    · by_cases hA1_pos : 0 < rA1
      · have hB1_z : rB1 = 0 := by clear * - h1_lin hA1_pos; omega
        have hB2_pos : 0 < rB2 := by clear * - hB_zero hB1_z; omega
        have hA2_z : rA2 = 0 := by clear * - h2_lin hB2_pos; omega
        obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB2 - rA1 := ⟨_, rfl⟩
        obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB2 := ⟨_, rfl⟩
        obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 - rA1 := ⟨_, rfl⟩
        have hb0_eq : b0.deg - 3 + rA1 = rem + c₁ := by
          clear * - hA2_z h1_lin h2_lin hrem hd12_le hsum1 hb0_3; omega
        have hc0_eq : c0.deg - 3 + rB2 = rem + b₁ := by
          clear * - hB1_z h1_lin h2_lin hrem hd12_le hsum1 hsum2 hc0_3; omega
        have hb0_ge_rB2 : rB2 ≤ b0.deg - 3 := by
          clear * - hA1_pos hB1_z hA2_z h1_lin h2_lin hbpw hcpw hb0_3; omega
        have hsum_lt : rB2 + rA1 < rem := by
          clear * - hend hb0_ge_rB2 hc0_eq hB1_z hA2_z hrem hd12_le; omega
        have hcore : d00 + rB2 + rA1 = rem ∧ 3 + d00 + rB2 + eb0 = b0.deg ∧ 3 + d00 + rA1 + ec0 = c0.deg := by
          clear * - hsum_lt hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
        refine ⟨d00, rB2, rA1, ⟨1, by decide⟩, ⟨0, by decide⟩, [d1, d2], [0, 0], [0, 0], eb0, ec0,
          rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
        · simp only [List.getElem_cons_zero]; exact hcore.2.1
        · simp only [List.getElem_cons_zero]; exact hcore.2.2
        · intro i hi; interval_cases i <;>
            (simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero, ↓reduceIte, zero_ne_one, one_ne_zero];
             clear * - h1_lin h2_lin hB1_z hA2_z; omega)
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hB1_z hA2_z hrem hd12_le; omega
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hB1_z hA2_z hrem hd12_le; omega
        · intro _ _ h; simp at h
        · intro _ i hi; interval_cases i <;> exact Or.inl rfl
        · intro _ i hi; interval_cases i <;> simp
        · intro i hi; interval_cases i <;> simp
      · have hA1_z : rA1 = 0 := by omega
        have hA2_pos : 0 < rA2 := by clear * - hA_zero hA1_z; omega
        have hB2_z : rB2 = 0 := by clear * - h2_lin hA2_pos; omega
        have hB1_pos : 0 < rB1 := by clear * - hB_zero hB2_z; omega
        obtain ⟨d00, hd00⟩ : ∃ x, x = rem - rB1 - rA2 := ⟨_, rfl⟩
        obtain ⟨eb0, heb0⟩ : ∃ x, x = b0.deg - 3 - d00 - rB1 := ⟨_, rfl⟩
        obtain ⟨ec0, hec0⟩ : ∃ x, x = c0.deg - 3 - d00 - rA2 := ⟨_, rfl⟩
        have hb0_eq : b0.deg - 3 + rA2 = rem + c₁ := by
          clear * - hA1_z h1_lin h2_lin hrem hd12_le hsum1 hb0_3; omega
        have hc0_eq : c0.deg - 3 + rB1 = rem + b₁ := by
          clear * - hB2_z h1_lin h2_lin hrem hd12_le hsum1 hsum2 hc0_3; omega
        have hnot_both : ¬ (b0.deg - 3 < rB1 ∧ c0.deg - 3 < rA2) := by
          clear * - hA1_z hB2_z h1_lin h2_lin hbpw hcpw hb0_3 hc0_3 hb1_2 hb2_2 hc1_2 hc2_2; omega
        have hsum_lt : rB1 + rA2 < rem := by
          clear * - hend hnot_both hb0_eq hc0_eq hA1_z hB2_z hrem hd12_le; omega
        have hcore : d00 + rB1 + rA2 = rem ∧ 3 + d00 + rB1 + eb0 = b0.deg ∧ 3 + d00 + rA2 + ec0 = c0.deg := by
          clear * - hsum_lt hd00 heb0 hec0 hb0_eq hc0_eq hb0_3 hc0_3; omega
        refine ⟨d00, rB1, rA2, ⟨0, by decide⟩, ⟨1, by decide⟩, [d1, d2], [0, 0], [0, 0], eb0, ec0,
          rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [List.sum_cons, List.sum_nil, add_zero]; clear * - hcore hrem hd12_le; omega
        · simp only [List.getElem_cons_zero]; exact hcore.2.1
        · simp only [List.getElem_cons_zero]; exact hcore.2.2
        · intro i hi; interval_cases i <;>
            (simp only [List.getElem_cons_zero, List.getElem_cons_succ, add_zero, ↓reduceIte, zero_ne_one, one_ne_zero];
             clear * - h1_lin h2_lin hA1_z hB2_z; omega)
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hA1_z hB2_z hrem hd12_le; omega
        · simp only [List.sum_cons, List.sum_nil, add_zero, List.map_cons, List.map_nil]
          clear * - hcore h1_lin h2_lin hA1_z hB2_z hrem hd12_le; omega
        · intro _ _ h; simp at h
        · intro _ i hi; interval_cases i <;> exact Or.inl rfl
        · intro _ i hi; interval_cases i <;> simp
        · intro i hi; interval_cases i <;> simp


private lemma s5e1_diag_originA1_over_int {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hend : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in)
    (hint_lt : s5DcapInt b_cur c_in < sr) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) ∧
      (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in → d_00 = 0) := by
  have hM2 : 2 ≤ M := by omega
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
    intro i hi; simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  let L_ec := (b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)
  let L_eb := (b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)
  have hL_ec_ne : L_ec ≠ [] := by intro h; have := congrArg List.length h; simp [L_ec, hblen, hclen] at this; omega
  have hL_eb_ne : L_eb ≠ [] := by intro h; have := congrArg List.length h; simp [L_eb, hblen, hclen] at this; omega
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_ec).2.resolve_left hL_ec_ne) with ⟨ks, hks_lt, hks_eq⟩
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_eb).2.resolve_left hL_eb_ne) with ⟨ke, hke_lt, hke_eq⟩
  have hks_m : ks < M - 1 := by simp [L_ec, hblen, hclen] at hks_lt; omega
  have hke_m : ke < M - 1 := by simp [L_eb, hblen, hclen] at hke_lt; omega
  have hks_v : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg = L_ec.foldr max 0 := by
    simpa [L_ec, List.getElem_tail] using hks_eq
  have hke_v : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg = L_eb.foldr max 0 := by
    simpa [L_eb, List.getElem_tail] using hke_eq
  obtain ⟨ds, hds_def⟩ : ∃ x, x = min (sr - s5DcapInt b_cur c_in) (min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3) (L_ec.foldr max 0)) := ⟨_, rfl⟩
  obtain ⟨de, hde_def⟩ : ∃ x, x = (sr - s5DcapInt b_cur c_in) - ds := ⟨_, rfl⟩
  have hds_le : ds ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3 ∧
      ds ≤ (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg := by
    have h1 := hds_def; rw [← hks_v] at h1; clear * - h1; omega
  have hde_le : de ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg - 3 ∧
      de ≤ (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg := by
    have h0 := hend; simp only [s5EndCap, hhd_b, hhd_c] at h0
    have h1 := hds_def
    have hks_v' : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg =
        ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0 := hks_v
    have hke_v' : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg =
        ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0 := hke_v
    rw [← hks_v', ← hke_v'] at h0; rw [← hks_v] at h1
    clear * - h0 h1 hde_def; omega
  have htot_sr : ds + de + s5DcapInt b_cur c_in = sr := by
    clear * - hds_def hde_def hint_lt; omega
  let d_int := s5DiagCaps b_cur c_in
  have hdil_d : d_int.length = M - 1 := hcaps_len
  obtain ⟨eb0, heb0_def⟩ : ∃ x, x = (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3 - ds := ⟨_, rfl⟩
  obtain ⟨ec0, hec0_def⟩ : ∃ x, x = (c_in[0]'(s5_lt0_len hclen hM3)).deg - 3 - de := ⟨_, rfl⟩
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2 - d_int[i.val]'(hdil_d.symm ▸ i.isLt) -
      (if i.val = ke then de else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 - d_int[i.val]'(hdil_d.symm ▸ i.isLt) -
      (if i.val = ks then ds else 0))
  have hebl : eb_int.length = M - 1 := by simp [eb_int]
  have hecl : ec_int.length = M - 1 := by simp [ec_int]
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil_d.symm ▸ hi) + (if i = ke then de else 0) +
          eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil_d.symm ▸ hi) + (if i = ks then ds else 0) +
          ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi]
    constructor <;> split_ifs with h <;> (try subst h) <;> (clear * - hbi2 hci2 hds_le hde_le; omega)
  have hb0_eq : 3 + ds + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg := by
    clear * - hb0 hds_le heb0_def; omega
  have hc0_eq : 3 + de + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg := by
    clear * - hc0 hde_le hec0_def; omega
  have hbsum : eb0 + eb_int.sum = c₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int ke de
      (by simp [hblen]) hdil_d hebl hke_m
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp := s5e1_map_deg_sum_cons b_cur (by clear * - hblen hM3; omega)
    have hds_s : d_int.sum = s5DcapInt b_cur c_in := rfl
    rw [hds_s] at ht
    generalize eb_int.sum = E_b at ht ⊢
    clear * - ht hsp hb0_eq htot_sr hsum1 hM2; omega
  have hcsum : ec0 + ec_int.sum = b₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int ks ds
      (by simp [hclen]) hdil_d hecl hks_m
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp := s5e1_map_deg_sum_cons c_in (by clear * - hclen hM3; omega)
    have hds_s : d_int.sum = s5DcapInt b_cur c_in := rfl
    rw [hds_s] at ht
    generalize ec_int.sum = E_c at ht ⊢
    clear * - ht hsp hc0_eq htot_sr hsum1 hsum2 hM2; omega
  refine ⟨0, ds, de, ⟨ks, hks_m⟩, ⟨ke, hke_m⟩, d_int, eb_int, ec_int, eb0, ec0,
    hdil_d, hebl, hecl, by change 0 + ds + de + s5DcapInt b_cur c_in = sr; omega,
    by simpa using hb0_eq, by simpa using hc0_eq,
    hpt, hbsum, hcsum, ?_, ?_, fun h => by omega, ?_, fun _ => rfl⟩
  · intro h1 h2 heq
    have hval : ks = ke := congrArg Fin.val heq
    subst hval; clear * - h1 h2 hds_le hde_le; omega
  · intro _ i hi
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi]
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    by_cases hle : (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg
    · left; clear * - hle hbi2 hci2; omega
    · right; clear * - hle hbi2 hci2; omega
  · intro i hi
    simp only [eb_int, ec_int, List.getElem_ofFn, d_int, hcaps_get i hi, heb0_def, hec0_def]
    exact s5e1_diag_path_ends_over_dom b_cur c_in hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
      hks_m hke_m hds_le hde_le i hi


private lemma s5_diag_originA1_dom {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in ∨
      sr ≤ s5DcapAll b_cur c_in ∨ (M = 3 ∧ sr ≤ b₁ ∧ sr ≤ c₁)) :
    ∃ (d_00 d_start d_end : ℕ) (j_start j_end : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = j_end.val then d_end else 0) + eb_int[i]'(by omega) =
          (b_cur[i + 1]'(by omega)).deg ∧
        2 + d_int[i]'(by omega) + (if i = j_start.val then d_start else 0) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → j_start ≠ j_end) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0) ∧
      (∀ i (hi : i < M - 1), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0 + 2) ∧
      (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in → d_00 = 0) := by
  have hM2 : 2 ≤ M := by omega
  by_cases hend : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in
  · by_cases hint : sr ≤ s5DcapInt b_cur c_in
    · have hall : sr ≤ s5DcapAll b_cur c_in := by simp only [s5DcapAll]; omega
      rcases s5e1_diag_path_ends_all b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hall with
        ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, _, hall_z, hint_z, hsum,
         hb0e, hc0e, hpt, hbs, hcs, hne, hdom⟩
      rcases hall_z hall with ⟨rfl, rfl⟩
      have hd0 : d_00 = 0 := hint_z hint
      subst hd0
      exact ⟨0, 0, 0, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hsum, hb0e, hc0e, hpt,
        by omega, by omega, hne, fun h => by omega, fun h => by omega, hdom rfl, fun _ => rfl⟩
    · exact s5e1_diag_originA1_over_int b_cur c_in hM3 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0
        hsum1 hsum2 hend (by omega)
  · by_cases hall : sr ≤ s5DcapAll b_cur c_in
    · rcases s5_diag_all_dom b_cur c_in sr hM2 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hall with
        ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
         hbs, hcs, hne, hfull, hdom0, hdom⟩
      exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
        by omega, by omega, hne, hfull, hdom0, hdom, fun h => (hend h).elim⟩
    · rcases hsr with h1 | h2 | ⟨hM3_eq, hsrb, hsrc⟩
      · exact (hend h1).elim
      · exact (hall h2).elim
      · subst hM3_eq
        rcases s5_diag_M3_over b_cur c_in hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hsum1 hsum2
          hsrb hsrc (by omega) (by omega) with
          ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
           hbs, hcs, hne, hfull, hdom0, hdom⟩
        exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdl, hebl, hecl, hd_tot, hb0e, hc0e, hpt,
          by omega, by omega, hne, hfull, hdom0, hdom, fun h => (hend h).elim⟩


private lemma s5_hub_swap_diag {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hall : sr ≤ s5DcapAll b_cur c_in)
    (k : ℕ) (hk1 : 1 ≤ k) (hkM : k < M) (hbk3 : 3 ≤ (b_cur[k]'(by omega)).deg)
    (hbk_le_0 : (b_cur[k]'(by omega)).deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg) :
    let b_sw := (b_cur.set 0 (b_cur[k]'(by omega))).set k (b_cur[0]'(s5_lt0_len hblen hM3))
    ∃ (d_00 d_end : ℕ) (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (_ : d_int.length = M - 1) (_ : eb_int.length = M - 1) (_ : ec_int.length = M - 1),
      b_sw.length = M ∧
      (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) ∧
      b_sw[0]'(by simp [b_sw, hblen]; omega) = b_cur[k]'(by omega) ∧
      b_sw[k]'(by simp [b_sw, hblen]; omega) = b_cur[0]'(s5_lt0_len hblen hM3) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ k → b_sw[i]'(by simp [b_sw, hblen]; omega) = b_cur[i]'(by omega)) ∧
      d_00 + d_end + d_int.sum = sr ∧
      3 + d_00 + eb0 = (b_sw[0]'(by simp [b_sw, hblen]; omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(by omega) + (if i = k - 1 then d_end else 0) + eb_int[i]'(by omega) =
          (b_sw[i + 1]'(by simp [b_sw, hblen]; omega)).deg ∧
        2 + d_int[i]'(by omega) + ec_int[i]'(by omega) =
          (c_in[i + 1]'(by omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      ((b_cur[k]'(by omega)).deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg →
        d_00 + d_end ≤ min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3) ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3)) := by
  intro b_sw
  have hbsw_len : b_sw.length = M := by simp [b_sw, hblen]
  have hbsw_0 : b_sw[0]'(by omega) = b_cur[k]'(hblen.symm ▸ hkM) := by
    dsimp only [b_sw]
    rw [List.getElem_set_ne (by omega), List.getElem_set_self]
  have hbsw_k : b_sw[k]'(by omega) = b_cur[0]'(s5_lt0_len hblen hM3) := by
    dsimp only [b_sw]; rw [List.getElem_set_self]
  have hbsw_other : ∀ i (hi : i < M), i ≠ 0 → i ≠ k → b_sw[i]'(by omega) = b_cur[i]'(by omega) := by
    intro i hi h0 hk; dsimp only [b_sw]
    rw [List.getElem_set_ne (Ne.symm hk), List.getElem_set_ne (Ne.symm h0)]
  have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) := by
    have hperm : b_sw.Perm b_cur := by
      have h1 : b_sw = b_cur.swap 0 k := by
        apply List.ext_getElem (by simp [hbsw_len, hblen])
        intro i hi1 hi2
        by_cases hi0 : i = 0
        · subst hi0; rw [hbsw_0, List.getElem_swap_left]; simp [hblen, hkM]
        · by_cases hik : i = k
          · subst hik; rw [hbsw_k, List.getElem_swap_right]; simp [hblen]; omega
          · rw [hbsw_other i (by omega) hi0 hik, List.getElem_swap_of_ne hi0 hik]
      rw [h1]; exact List.swap_perm b_cur 0 k
    exact Multiset.coe_eq_coe.mpr hperm
  obtain ⟨A, hA⟩ : ∃ x, x = (b_cur[k]'(hblen.symm ▸ hkM)).deg - 3 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x, x = (c_in[0]'(s5_lt0_len hclen hM3)).deg - 3 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ x, x = (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ x, x = (c_in[k]'(hclen.symm ▸ hkM)).deg - 2 := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x, x = min A B := ⟨_, rfl⟩
  obtain ⟨x3, hx3⟩ : ∃ x, x = min C D := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x, x = min (B - x1) (C - x3) := ⟨_, rfl⟩
  have hflow : min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3) ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3) +
      min ((b_cur[k]'(hblen.symm ▸ hkM)).deg - 2) ((c_in[k]'(hclen.symm ▸ hkM)).deg - 2) ≤ x1 + x2 + x3 := by
    have hck2 : 2 ≤ (c_in[k]'(hclen.symm ▸ hkM)).deg := hc2 _ (List.getElem_mem _)
    clear * - hA hB hC hD hx1 hx2 hx3 hb0 hc0 hbk3 hck2 hbk_le_0; omega
  let caps := List.ofFn (fun i : Fin (M - 1) =>
    if i.val = k - 1 then x3
    else min ((b_cur[i.val + 1]'(by omega)).deg - 2) ((c_in[i.val + 1]'(by omega)).deg - 2))
  have hcaps_len : caps.length = M - 1 := by simp [caps]
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_rel : caps.sum + min ((b_cur[k]'(hblen.symm ▸ hkM)).deg - 2)
      ((c_in[k]'(hclen.symm ▸ hkM)).deg - 2) = s5DcapInt b_cur c_in + x3 := by
    have hold : s5DcapInt b_cur c_in =
        (List.ofFn (fun i : Fin (M - 1) =>
          min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
            ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))).sum := by
      dsimp only [s5DcapInt]; congr 1
      apply List.ext_getElem (by simp [hblen, hclen])
      intro i hi _; simp [List.getElem_tail]
    have hdiff : ∀ (n : ℕ) (f g : Fin n → ℕ) (j : Fin n),
        (∀ i : Fin n, i ≠ j → f i = g i) →
        (List.ofFn f).sum + g j = (List.ofFn g).sum + f j := by
      intro n f g j hfg
      rw [List.sum_ofFn, List.sum_ofFn]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hcongr : ∑ i ∈ Finset.univ.erase j, f i = ∑ i ∈ Finset.univ.erase j, g i :=
        Finset.sum_congr rfl (fun i hi => hfg i (Finset.ne_of_mem_erase hi))
      rw [hcongr]; omega
    have hd := hdiff (M - 1)
      (fun i : Fin (M - 1) => if i.val = k - 1 then x3
        else min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
          ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))
      (fun i : Fin (M - 1) =>
        min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
          ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))
      ⟨k - 1, by clear * - hk1 hkM; omega⟩
      (fun i hi => by have hv : i.val ≠ k - 1 := fun h => hi (Fin.ext h); simp [hv])
    have hk_eq : k - 1 + 1 = k := by clear * - hk1; omega
    simp only [↓reduceIte, hk_eq] at hd
    rw [hold]; exact hd
  have hcaps_sum : caps.sum + x1 + x2 ≥ sr := by
    have hall' := hall
    simp only [s5DcapAll, hhd_b, hhd_c] at hall'
    clear * - hcaps_rel hall' hflow; omega
  obtain ⟨sr_int, hsr_int⟩ : ∃ x, x = min sr caps.sum := ⟨_, rfl⟩
  rcases s5e1_list_cap_alloc caps sr_int (by clear * - hsr_int; omega) with ⟨d_int, hdil, hd_le, hd_sum⟩
  obtain ⟨rem, hrem⟩ : ∃ x, x = sr - sr_int := ⟨_, rfl⟩
  obtain ⟨d_end, hd_end⟩ : ∃ x, x = min rem x2 := ⟨_, rfl⟩
  obtain ⟨d_00, hd_00⟩ : ∃ x, x = rem - d_end := ⟨_, rfl⟩
  have hd00_le : d_00 ≤ x1 := by clear * - hcaps_sum hsr_int hrem hd_end hd_00; omega
  have hde_le : d_end ≤ x2 := by clear * - hd_end; omega
  have hd_tot_eq : d_00 + d_end + sr_int = sr := by clear * - hsr_int hrem hd_end hd_00; omega
  obtain ⟨eb0, heb0⟩ : ∃ x, x = A - d_00 := ⟨_, rfl⟩
  obtain ⟨ec0, hec0⟩ : ∃ x, x = B - d_00 - d_end := ⟨_, rfl⟩
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_sw[i.val + 1]'(s5_lt_succ_len hbsw_len i.isLt)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len i; omega) -
      (if i.val = k - 1 then d_end else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len i; omega))
  have hdil' : d_int.length = M - 1 := hdil.trans hcaps_len
  have hebl' : eb_int.length = M - 1 := by simp [eb_int]
  have hecl' : ec_int.length = M - 1 := by simp [ec_int]
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil'.symm ▸ hi) + (if i = k - 1 then d_end else 0) +
          eb_int[i]'(hebl'.symm ▸ hi) =
        (b_sw[i + 1]'(s5_lt_succ_len hbsw_len hi)).deg ∧
      2 + d_int[i]'(hdil'.symm ▸ hi) + ec_int[i]'(hecl'.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := by
    intro i hi
    have hdi := hd_le i (by clear * - hcaps_len hi; omega)
    simp only [caps, List.getElem_ofFn] at hdi
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn]
    by_cases hik : i = k - 1
    · subst hik
      have hk_eq : k - 1 + 1 = k := by clear * - hk1; omega
      simp only [↓reduceIte, hk_eq] at hdi hci2 ⊢
      rw [hbsw_k]
      constructor
      · clear * - hb0 hdi hde_le hx2 hx3 hC; omega
      · clear * - hci2 hdi hx3 hD; omega
    · simp only [hik, ↓reduceIte] at hdi ⊢
      rw [hbsw_other (i + 1) (by clear * - hi; omega) (by omega) (by clear * - hik hk1; omega)]
      have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
      constructor <;> (clear * - hbi2 hci2 hdi; omega)
  have hbsw_sum : (b_sw.map S5Item.deg).sum = (b_cur.map S5Item.deg).sum := by
    have := congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hbsw_ms
    simpa using this
  have h0_b_eq : 3 + d_00 + eb0 = (b_sw[0]'(s5_lt0_len hbsw_len hM3)).deg := by
    rw [hbsw_0]; clear * - hbk3 hd00_le heb0 hx1 hA; omega
  have h0_c_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg := by
    clear * - hc0 hd00_le hde_le hec0 hx1 hx2 hB; omega
  have hbsum : eb0 + eb_int.sum = c₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_sw.tail d_int eb_int (k - 1) d_end
      (by simp [hbsw_len]) hdil' hebl' (by clear * - hk1 hkM; omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp := s5e1_map_deg_sum_cons b_sw (by clear * - hbsw_len hM3; omega)
    generalize eb_int.sum = E_b at ht ⊢
    clear * - ht hsp h0_b_eq hd_sum hd_tot_eq hbsw_sum hsum1 hM3; omega
  have hcsum : ec0 + ec_int.sum = b₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int 0 0
      (by simp [hclen]) hdil' hecl' (by clear * - hM3; omega)
      (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp := s5e1_map_deg_sum_cons c_in (by clear * - hclen hM3; omega)
    generalize ec_int.sum = E_c at ht ⊢
    clear * - ht hsp h0_c_eq hd_sum hd_tot_eq hsum1 hsum2 hM3; omega
  refine ⟨d_00, d_end, d_int, eb_int, ec_int, eb0, ec0, hdil', hebl', hecl',
    hbsw_len, hbsw_ms, hbsw_0, hbsw_k, hbsw_other,
    by rw [hd_sum]; exact hd_tot_eq, h0_b_eq, h0_c_eq,
    hpt, hbsum, hcsum, ?_⟩
  intro hbk_le
  have hx3_ge : min ((b_cur[k]'(hblen.symm ▸ hkM)).deg - 2)
      ((c_in[k]'(hclen.symm ▸ hkM)).deg - 2) ≤ x3 := by
    clear * - hx3 hC hD hbk_le; omega
  have hcaps_ge : s5DcapInt b_cur c_in ≤ caps.sum := by
    clear * - hcaps_rel hx3_ge; omega
  have hall' := hall
  simp only [s5DcapAll, hhd_b, hhd_c] at hall'
  clear * - hall' hcaps_ge hsr_int hrem hd_end hd_00; omega


private lemma s5_pullback_finRange_split2 {n : ℕ} (w : Fin n → ℕ) (L1 L3 : List ℕ)
    (hsplit : (L1 : Multiset ℕ) + (L3 : Multiset ℕ) = ((List.finRange n).map w : Multiset ℕ)) :
    ∃ P1 P3 : List (Fin n),
      P1.length = L1.length ∧ P3.length = L3.length ∧
      (P1 : Multiset (Fin n)) + (P3 : Multiset (Fin n)) = (List.finRange n : Multiset (Fin n)) ∧
      (P1.map w : Multiset ℕ) = (L1 : Multiset ℕ) ∧ (P3.map w : Multiset ℕ) = (L3 : Multiset ℕ) ∧
      (P1.map w).sum = L1.sum ∧ (P3.map w).sum = L3.sum := by
  have haux : ∀ (S : List (Fin n)) (A B : List ℕ),
      (A : Multiset ℕ) + (B : Multiset ℕ) = (S.map w : Multiset ℕ) →
      ∃ P1 P3 : List (Fin n),
        P1.length = A.length ∧ P3.length = B.length ∧
        (P1 : Multiset (Fin n)) + (P3 : Multiset (Fin n)) = (S : Multiset (Fin n)) ∧
        (P1.map w : Multiset ℕ) = (A : Multiset ℕ) ∧ (P3.map w : Multiset ℕ) = (B : Multiset ℕ) := by
    intro S
    induction S with
    | nil =>
      intro A B h
      have hAB : A = [] ∧ B = [] := by
        have := congrArg Multiset.card h; simpa using this
      rcases hAB with ⟨rfl, rfl⟩
      exact ⟨[], [], rfl, rfl, by simp, rfl, rfl⟩
    | cons u rest ih =>
      intro A B h
      have hmem : w u ∈ (A : Multiset ℕ) + (B : Multiset ℕ) := by rw [h]; simp
      rcases Multiset.mem_add.mp hmem with hA | hB
      · have huA : w u ∈ A := Multiset.mem_coe.mp hA
        rcases List.append_of_mem huA with ⟨A1, A2, rfl⟩
        have h1 : ((A1 ++ w u :: A2 : List ℕ) : Multiset ℕ) = w u ::ₘ ((A1 ++ A2 : List ℕ) : Multiset ℕ) := by
          simp
        have h' : ((A1 ++ A2 : List ℕ) : Multiset ℕ) + (B : Multiset ℕ) = (rest.map w : Multiset ℕ) := by
          rw [h1, List.map_cons, ← Multiset.cons_coe, Multiset.cons_add] at h
          exact (Multiset.cons_inj_right (w u)).mp h
        rcases ih (A1 ++ A2) B h' with ⟨P1, P3, hl1, hl3, hms, h1m, h3m⟩
        refine ⟨u :: P1, P3, by simp [hl1]; omega, hl3, ?_, ?_, h3m⟩
        · simp only [← Multiset.cons_coe, Multiset.cons_add, hms]
        · simp only [List.map_cons, ← Multiset.cons_coe, h1m, h1]
      · have huB : w u ∈ B := Multiset.mem_coe.mp hB
        rcases List.append_of_mem huB with ⟨B1, B2, rfl⟩
        have h1 : ((B1 ++ w u :: B2 : List ℕ) : Multiset ℕ) = w u ::ₘ ((B1 ++ B2 : List ℕ) : Multiset ℕ) := by
          simp
        have h' : (A : Multiset ℕ) + ((B1 ++ B2 : List ℕ) : Multiset ℕ) = (rest.map w : Multiset ℕ) := by
          rw [h1, List.map_cons, ← Multiset.cons_coe, Multiset.add_cons] at h
          exact (Multiset.cons_inj_right (w u)).mp h
        rcases ih A (B1 ++ B2) h' with ⟨P1, P3, hl1, hl3, hms, h1m, h3m⟩
        refine ⟨P1, u :: P3, hl1, by simp [hl3]; omega, ?_, h1m, ?_⟩
        · simp only [← Multiset.cons_coe, Multiset.add_cons, hms]
        · simp only [List.map_cons, ← Multiset.cons_coe, h3m, h1]
  rcases haux (List.finRange n) L1 L3 hsplit with ⟨P1, P3, hl1, hl3, hms, h1m, h3m⟩
  exact ⟨P1, P3, hl1, hl3, hms, h1m, h3m,
    by simpa using congrArg Multiset.sum h1m, by simpa using congrArg Multiset.sum h3m⟩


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


private lemma s5_ops_split_le2 (L : List S5Op) (hL : ∀ op ∈ L, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) :
    (∀ op ∈ L.filter (fun op => decide (2 ≤ s5OpDF op)), s5OpDF op = 2) ∧
    2 * (L.filter (fun op => decide (2 ≤ s5OpDF op))).length +
      (L.filter (fun op => decide (s5OpDF op = 1))).length = s5OpsDF L := by
  refine ⟨fun op hop => by have h1 := List.mem_filter.mp hop; have h2 := hL op h1.1; simp at h1; omega, ?_⟩
  induction L with
  | nil => simp [s5OpsDF]
  | cons a r ih =>
    have ha := hL a (by simp); have ihr := ih (fun x hx => hL x (by simp [hx]))
    by_cases h1 : s5OpDF a = 1
    · simp only [List.filter_cons, h1, show ¬ (2 ≤ 1) by omega, decide_false, decide_true,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, s5OpsDF]; omega
    · have h2 : s5OpDF a = 2 := by omega
      simp only [List.filter_cons, h2, le_refl, decide_true, show ¬ (2 = 1) by omega, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, s5OpsDF]; omega


private lemma s5_box_l1_split_ops {M : ℕ} (hM3 : 3 ≤ M) (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops = [] ∧
      (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops = [])
    (bag0 bag1 bag3 : List (S5Op × Fin 3))
    (hbag0 : (bag0.map Prod.fst : Multiset S5Op) = ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops : Multiset S5Op))
    (hbag1 : (bag1.map Prod.fst : Multiset S5Op) =
      ((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten : Multiset S5Op))
    (hbag3 : (bag3.map Prod.fst : Multiset S5Op) =
      ((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten : Multiset S5Op))
    (hbag1_fac : ∀ p ∈ bag1, p.2 = 0 ∨ p.2 = 1) (hbag3_fac : ∀ p ∈ bag3, p.2 = 0 ∨ p.2 = 2) :
    ∃ (wOps0 cOps0 : List (S5Op × Fin 3)) (wOpsI cOpsI : Fin (M - 1) → List (S5Op × Fin 3)),
      wOps0.map Prod.fst = (b_cur[0]'(s5_lt0_len hblen hM3)).ops ∧
      cOps0.map Prod.fst = (c_in[0]'(s5_lt0_len hclen hM3)).ops ∧
      (∀ u : Fin (M - 1), (wOpsI u).map Prod.fst = (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops) ∧
      (∀ u : Fin (M - 1), (cOpsI u).map Prod.fst = (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops) ∧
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
  rcases s5_split_placed_over_lists [(b_cur[0]'(s5_lt0_len hblen hM3)).ops, (c_in[0]'(s5_lt0_len hclen hM3)).ops] bag0
      (by simpa using hbag0) with ⟨pls0, hpls0_len, hpls0_get, hpls0_ms⟩
  let wOps0 := pls0[0]'(by simp [hpls0_len]); let cOps0 := pls0[1]'(by simp [hpls0_len])
  let L1_pairs := (P1_nt.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten
  let L3_pairs := (P3_nt.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten
  have hL1_flat : L1_pairs.flatten = (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]
  have hL3_flat : L3_pairs.flatten = (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]
  have hL1_len : L1_pairs.length = 2 * P1_nt.length := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL3_len : L3_pairs.length = 2 * P3_nt.length := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL_get_gen : ∀ (L : List (Fin (M - 1))) (j : ℕ) (hj : j < L.length),
      let K := (L.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten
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
        have hK : K = (b_cur[a.val + 1]'(s5_lt_succ_len hblen a.isLt)).ops :: (c_in[a.val + 1]'(s5_lt_succ_len hclen a.isLt)).ops ::
            (r.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten := by simp [K]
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


private lemma s5_place_2ops_exact (ops0 ops1 ops3 : List S5Op)
    (h0 : ∀ op ∈ ops0, s5OpDF op = 2) (h1 : ∀ op ∈ ops1, s5OpDF op = 2)
    (h3 : ∀ op ∈ ops3, s5OpDF op = 2)
    {lo0 hi0 lo1 hi1 lo2 hi2 : ℕ}
    (hL0 : (lo0 + 1) / 2 ≤ hi0 / 2)
    (hL1 : (lo1 + 1) / 2 ≤ min (hi1 / 2) (ops0.length + ops1.length))
    (hL2 : (lo2 + 1) / 2 ≤ min (hi2 / 2) (ops0.length + ops3.length))
    (hlo : (lo0 + 1) / 2 + (lo1 + 1) / 2 + (lo2 + 1) / 2 ≤ ops0.length + ops1.length + ops3.length)
    (hhi : ops0.length + ops1.length + ops3.length ≤
      hi0 / 2 + min (hi1 / 2) (ops0.length + ops1.length) + min (hi2 / 2) (ops0.length + ops3.length)) :
    ∃ pl0 pl1 pl3 : List (S5Op × Fin 3),
      pl0.map Prod.fst = ops0 ∧ pl1.map Prod.fst = ops1 ∧ pl3.map Prod.fst = ops3 ∧
      (∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1) ∧ (∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2) ∧
      let F0 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
        (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum
      let F1 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
        (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum
      let F2 := (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
        (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum
      lo0 ≤ F0 ∧ F0 ≤ hi0 ∧ lo1 ≤ F1 ∧ F1 ≤ hi1 ∧ lo2 ≤ F2 ∧ F2 ≤ hi2 := by
  let k0 := ops0.length; let k1 := ops1.length; let k3 := ops3.length
  let K := k0 + k1 + k3
  let L0 := (lo0 + 1) / 2; let U0 := hi0 / 2
  let L1 := (lo1 + 1) / 2; let U1 := min (hi1 / 2) (k0 + k1)
  let L2 := (lo2 + 1) / 2; let U2 := min (hi2 / 2) (k0 + k3)
  let n0 := min U0 (K - L1 - L2)
  let n1 := min U1 (K - n0 - L2)
  let n2 := K - n0 - n1
  have hn : L0 ≤ n0 ∧ n0 ≤ U0 ∧ L1 ≤ n1 ∧ n1 ≤ U1 ∧ L2 ≤ n2 ∧ n2 ≤ U2 ∧ n0 + n1 + n2 = K := by
    dsimp only [n0, n1, n2, L0, U0, L1, U1, L2, U2, K, k0, k1, k3] at *
    clear * - hL0 hL1 hL2 hlo hhi; omega
  let a1 := min k1 n1
  let a3 := min k3 n2
  let b1 := n1 - a1
  let b2 := n2 - a3
  have hab : a1 ≤ k1 ∧ a3 ≤ k3 ∧ b1 + b2 ≤ k0 ∧
      (k0 - (b1 + b2)) + (k1 - a1) + (k3 - a3) = n0 ∧ b1 + a1 = n1 ∧ b2 + a3 = n2 := by
    dsimp only [a1, a3, b1, b2, U1, U2, K] at hn ⊢
    clear * - hn; omega
  let pl1 := (ops1.take a1).map (fun op => (op, (1 : Fin 3))) ++
    (ops1.drop a1).map (fun op => (op, (0 : Fin 3)))
  let pl3 := (ops3.take a3).map (fun op => (op, (2 : Fin 3))) ++
    (ops3.drop a3).map (fun op => (op, (0 : Fin 3)))
  let pl0 := (ops0.take b1).map (fun op => (op, (1 : Fin 3))) ++
    ((ops0.drop b1).take b2).map (fun op => (op, (2 : Fin 3))) ++
    (ops0.drop (b1 + b2)).map (fun op => (op, (0 : Fin 3)))
  have hsum2 : ∀ (L : List S5Op) (t f : Fin 3), (∀ op ∈ L, s5OpDF op = 2) →
      ((L.map (fun op => (op, t))).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum =
      if t = f then 2 * L.length else 0 := by
    intro L t f hL; induction L with
    | nil => simp
    | cons op r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hL op (by simp),
        ih (fun x hx => hL x (by simp [hx]))]
      split_ifs <;> omega
  have hfst0 : pl0.map Prod.fst = ops0 := by
    dsimp only [pl0]
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_id', List.append_assoc]
    have h1 : (ops0.drop b1).take b2 ++ ops0.drop (b1 + b2) = ops0.drop b1 := by
      rw [show ops0.drop (b1 + b2) = (ops0.drop b1).drop b2 by rw [List.drop_drop]]
      exact List.take_append_drop b2 (ops0.drop b1)
    rw [h1, List.take_append_drop]
  have hfst1 : pl1.map Prod.fst = ops1 := by
    dsimp only [pl1]; simp only [List.map_append, List.map_map, Function.comp_def, List.map_id']
    exact List.take_append_drop a1 ops1
  have hfst3 : pl3.map Prod.fst = ops3 := by
    dsimp only [pl3]; simp only [List.map_append, List.map_map, Function.comp_def, List.map_id']
    exact List.take_append_drop a3 ops3
  have h0t : ∀ op ∈ ops0.take b1, s5OpDF op = 2 := fun op hop => h0 op (List.mem_of_mem_take hop)
  have h0m : ∀ op ∈ (ops0.drop b1).take b2, s5OpDF op = 2 := fun op hop =>
    h0 op (List.mem_of_mem_drop (List.mem_of_mem_take hop))
  have h0d : ∀ op ∈ ops0.drop (b1 + b2), s5OpDF op = 2 := fun op hop => h0 op (List.mem_of_mem_drop hop)
  have h1t : ∀ op ∈ ops1.take a1, s5OpDF op = 2 := fun op hop => h1 op (List.mem_of_mem_take hop)
  have h1d : ∀ op ∈ ops1.drop a1, s5OpDF op = 2 := fun op hop => h1 op (List.mem_of_mem_drop hop)
  have h3t : ∀ op ∈ ops3.take a3, s5OpDF op = 2 := fun op hop => h3 op (List.mem_of_mem_take hop)
  have h3d : ∀ op ∈ ops3.drop a3, s5OpDF op = 2 := fun op hop => h3 op (List.mem_of_mem_drop hop)
  have hF0 : (pl0.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum = 2 * n0 := by
    dsimp only [pl0, pl1, pl3]; simp only [List.map_append, List.sum_append]
    rw [hsum2 _ 1 0 h0t, hsum2 _ 2 0 h0m, hsum2 _ 0 0 h0d,
      hsum2 _ 1 0 h1t, hsum2 _ 0 0 h1d, hsum2 _ 2 0 h3t, hsum2 _ 0 0 h3d]
    simp only [List.length_drop]
    dsimp only [k0, k1, k3] at hab; clear * - hab; simp; omega
  have hF1 : (pl0.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 2 * n1 := by
    dsimp only [pl0, pl1]; simp only [List.map_append, List.sum_append]
    rw [hsum2 _ 1 1 h0t, hsum2 _ 2 1 h0m, hsum2 _ 0 1 h0d, hsum2 _ 1 1 h1t, hsum2 _ 0 1 h1d]
    simp only [List.length_take]
    dsimp only [k0, k1] at hab; clear * - hab; simp; omega
  have hF2 : (pl0.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum = 2 * n2 := by
    dsimp only [pl0, pl3]; simp only [List.map_append, List.sum_append]
    rw [hsum2 _ 1 2 h0t, hsum2 _ 2 2 h0m, hsum2 _ 0 2 h0d, hsum2 _ 2 2 h3t, hsum2 _ 0 2 h3d]
    simp only [List.length_take, List.length_drop]
    dsimp only [k0, k3] at hab; clear * - hab; simp; omega
  refine ⟨pl0, pl1, pl3, hfst0, hfst1, hfst3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; dsimp only [pl1] at hz; rcases List.mem_append.mp hz with hm | hm <;>
      (rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; simp)
  · intro z hz; dsimp only [pl3] at hz; rcases List.mem_append.mp hz with hm | hm <;>
      (rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; simp)
  · rw [hF0]; dsimp only [L0] at hn; clear * - hn; omega
  · rw [hF0]; dsimp only [U0] at hn; clear * - hn; omega
  · rw [hF1]; dsimp only [L1] at hn; clear * - hn; omega
  · rw [hF1]; dsimp only [U1] at hn; clear * - hn; omega
  · rw [hF2]; dsimp only [L2] at hn; clear * - hn; omega
  · rw [hF2]; dsimp only [U2] at hn; clear * - hn; omega


private lemma s5_exact2_cond_of_part {hi0 hi1 hi2 k0 k1 k3 W0 W1 W3 u0 u1 u3 n0 : ℕ}
    (hhi0 : 1 ≤ hi0) (hCap0 : 2 ≤ W0 + W1 + W3 + u0 + u1 + u3) (hn0_lt : n0 < hi1 + hi2)
    (hHisum : hi0 + hi1 + hi2 = 2 * (k0 + k1 + k3) + (W0 + W1 + W3 + u0 + u1 + u3) + n0)
    (hB1 : 2 * k1 + W1 + u1 ≤ hi0 + hi1) (hB3 : 2 * k3 + W3 + u3 ≤ hi0 + hi2)
    (hnoE1a : ¬ (W0 + W1 + u0 + u1 + n0 = 0 ∧ hi1 % 2 = 1))
    (hnoE1b : ¬ (W0 + W3 + u0 + u3 + n0 = 0 ∧ hi2 % 2 = 1))
    (hnoE2a : ¬ (hi1 + W0 + W3 + u0 + u3 = 0 ∧
      (hi0 - (W0 + W1 + W3 + u0 + u1 + u3)) % 2 = 1 ∧ (hi2 - (W0 + W3 + u0 + u3 + n0)) % 2 = 1))
    (hnoE2b : ¬ (hi2 + W0 + W1 + u0 + u1 = 0 ∧
      (hi0 - (W0 + W1 + W3 + u0 + u1 + u3)) % 2 = 1 ∧ (hi1 - (W0 + W1 + u0 + u1 + n0)) % 2 = 1))
    (hnoE3a : ¬ (hi0 + hi1 = 2 * k1 ∧ hi0 % 2 = 1))
    (hnoE3b : ¬ (hi0 + hi2 = 2 * k3 ∧ hi0 % 2 = 1)) :
    let lo0 := hi0 - (W0 + W1 + W3 + u0 + u1 + u3)
    let lo1 := hi1 - (W0 + W1 + u0 + u1 + n0)
    let lo2 := hi2 - (W0 + W3 + u0 + u3 + n0)
    (lo0 + 1) / 2 ≤ hi0 / 2 ∧
    (lo1 + 1) / 2 ≤ min (hi1 / 2) (k0 + k1) ∧
    (lo2 + 1) / 2 ≤ min (hi2 / 2) (k0 + k3) ∧
    (lo0 + 1) / 2 + (lo1 + 1) / 2 + (lo2 + 1) / 2 ≤ k0 + k1 + k3 ∧
    k0 + k1 + k3 ≤ hi0 / 2 + min (hi1 / 2) (k0 + k1) + min (hi2 / 2) (k0 + k3) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · clear * - hCap0; omega
  · clear * - hHisum hB3 hnoE1a; omega
  · clear * - hHisum hB1 hnoE1b; omega
  · clear * - hhi0 hCap0 hn0_lt hHisum hB1 hB3 hnoE2a hnoE2b; omega
  · clear * - hCap0 hHisum hB1 hB3 hnoE3a hnoE3b; omega


private lemma s5_box_l2_eq2_split_ops {M : ℕ} (hM3 : 3 ≤ M) (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (P1_nt P3_nt cl : List (Fin (M - 1))) (w : Fin (M - 1)) (fw : Fin 3)
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + ({w} : Multiset (Fin (M - 1))) +
      (P3_nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops = [] ∧ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops = [])
    (bag0 bag1 bag3 : List (S5Op × Fin 3))
    (hbag0 : (bag0.map Prod.fst : Multiset S5Op) = ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops : Multiset S5Op))
    (hbag1 : (bag1.map Prod.fst : Multiset S5Op) =
      ((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten : Multiset S5Op))
    (hbag3 : (bag3.map Prod.fst : Multiset S5Op) =
      ((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten : Multiset S5Op))
    (hbag1_fac : ∀ p ∈ bag1, p.2 = 0 ∨ p.2 = 1) (hbag3_fac : ∀ p ∈ bag3, p.2 = 0 ∨ p.2 = 2) :
    ∃ (wOps0 cOps0 : List (S5Op × Fin 3)) (wOpsI cOpsI : Fin (M - 1) → List (S5Op × Fin 3)),
      wOps0.map Prod.fst = (b_cur[0]'(s5_lt0_len hblen hM3)).ops ∧
      cOps0.map Prod.fst = (c_in[0]'(s5_lt0_len hclen hM3)).ops ∧
      (∀ u : Fin (M - 1), (wOpsI u).map Prod.fst = (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops) ∧
      (∀ u : Fin (M - 1), (cOpsI u).map Prod.fst = (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops) ∧
      (∀ u ∈ P1_nt, (∀ p ∈ wOpsI u, p.2 = 0 ∨ p.2 = 1) ∧ (∀ p ∈ cOpsI u, p.2 = 0 ∨ p.2 = 1)) ∧
      ((∀ p ∈ wOpsI w, p.2 = fw) ∧ (∀ p ∈ cOpsI w, p.2 = fw)) ∧
      (∀ u ∈ P3_nt, (∀ p ∈ wOpsI u, p.2 = 0 ∨ p.2 = 2) ∧ (∀ p ∈ cOpsI u, p.2 = 0 ∨ p.2 = 2)) ∧
      (∀ u ∈ cl, wOpsI u = [] ∧ cOpsI u = []) ∧
      (∀ f : Fin 3, (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
        (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum =
        (bag0.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) ∧
      (∀ f : Fin 3,
        (∑ u : Fin (M - 1), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) +
        (∑ u : Fin (M - 1), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) =
        (bag1.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum +
        (if fw = f then (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF else 0) +
        (bag3.map (fun z : S5Op × Fin 3 => if z.2 = f then s5OpDF z.1 else 0)).sum) := by
  rcases s5_split_placed_over_lists [(b_cur[0]'(s5_lt0_len hblen hM3)).ops, (c_in[0]'(s5_lt0_len hclen hM3)).ops] bag0
      (by simpa using hbag0) with ⟨pls0, hpls0_len, hpls0_get, hpls0_ms⟩
  let wOps0 := pls0[0]'(by simp [hpls0_len]); let cOps0 := pls0[1]'(by simp [hpls0_len])
  let L1_pairs := (P1_nt.map (fun u => [(b_cur[u.val + 1]'(by omega)).ops, (c_in[u.val + 1]'(by omega)).ops])).flatten
  let L3_pairs := (P3_nt.map (fun u => [(b_cur[u.val + 1]'(by omega)).ops, (c_in[u.val + 1]'(by omega)).ops])).flatten
  have hL1_flat : L1_pairs.flatten =
      (P1_nt.map (fun u => (b_cur[u.val + 1]'(by omega)).ops ++ (c_in[u.val + 1]'(by omega)).ops)).flatten := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]
  have hL3_flat : L3_pairs.flatten =
      (P3_nt.map (fun u => (b_cur[u.val + 1]'(by omega)).ops ++ (c_in[u.val + 1]'(by omega)).ops)).flatten := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]
  have hL1_len : L1_pairs.length = 2 * P1_nt.length := by
    dsimp only [L1_pairs]; clear * - ; induction P1_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL3_len : L3_pairs.length = 2 * P3_nt.length := by
    dsimp only [L3_pairs]; clear * - ; induction P3_nt with | nil => simp | cons a r ih => simp [ih]; omega
  have hL_get_gen : ∀ (L : List (Fin (M - 1))) (j : ℕ) (hj : j < L.length),
      let K := (L.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten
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
        have hK : K = (b_cur[a.val + 1]'(s5_lt_succ_len hblen a.isLt)).ops :: (c_in[a.val + 1]'(s5_lt_succ_len hclen a.isLt)).ops ::
            (r.map (fun u => [(b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops, (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops])).flatten := by simp [K]
        have := ih j' hj' (by rw [hK, List.length_cons, List.length_cons] at h1; omega)
          (by rw [hK, List.length_cons, List.length_cons] at h2; omega)
        simpa [hK, show 2 * (j' + 1) = (2 * j') + 2 by omega, show 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 by omega] using this
  rcases s5_split_placed_over_lists L1_pairs bag1 (by rw [hL1_flat]; exact hbag1) with ⟨pls1, hpls1_len, hpls1_get, hpls1_ms⟩
  rcases s5_split_placed_over_lists L3_pairs bag3 (by rw [hL3_flat]; exact hbag3) with ⟨pls3, hpls3_len, hpls3_get, hpls3_ms⟩
  have hpart_app : ((P1_nt ++ [w] ++ P3_nt ++ cl : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    simp only [← Multiset.coe_add, Multiset.coe_singleton]; exact hpart
  have hnd_all : (P1_nt ++ [w] ++ P3_nt ++ cl).Nodup :=
    (Multiset.coe_eq_coe.mp hpart_app).nodup_iff.mpr (List.nodup_finRange _)
  have hnd1 : P1_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).1
  have hnd3 : P3_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
  have hw_not1 : w ∉ P1_nt := fun h => (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1).2.2 w h w (by simp) rfl
  have hw_not3 : w ∉ P3_nt := fun h => (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 w (by simp) w h rfl
  have hw_notc : w ∉ cl := fun h => (List.nodup_append.mp hnd_all).2.2 w (by simp) w h rfl
  have hdisj13 : ∀ u ∈ P1_nt, u ∉ P3_nt := fun u h1 h3 => (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.2 u (by simp [h1]) u h3 rfl
  have hdisj1c : ∀ u ∈ P1_nt, u ∉ cl := fun u h1 hc => (List.nodup_append.mp hnd_all).2.2 u (by simp [h1]) u hc rfl
  have hdisj3c : ∀ u ∈ P3_nt, u ∉ cl := fun u h3 hc => (List.nodup_append.mp hnd_all).2.2 u (by simp [h3]) u hc rfl
  let wOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    if h1 : u ∈ P1_nt then pls1[2 * P1_nt.idxOf u]'(by have := List.idxOf_lt_length_of_mem h1; omega)
    else if h3 : u ∈ P3_nt then pls3[2 * P3_nt.idxOf u]'(by have := List.idxOf_lt_length_of_mem h3; omega)
    else if u = w then (b_cur[w.val + 1]'(by omega)).ops.map (fun op => (op, fw))
    else []
  let cOpsI : Fin (M - 1) → List (S5Op × Fin 3) := fun u =>
    if h1 : u ∈ P1_nt then pls1[2 * P1_nt.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem h1; omega)
    else if h3 : u ∈ P3_nt then pls3[2 * P3_nt.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem h3; omega)
    else if u = w then (c_in[w.val + 1]'(by omega)).ops.map (fun op => (op, fw))
    else []
  have hmem_all : ∀ u : Fin (M - 1), u ∈ P1_nt ∨ u = w ∨ u ∈ P3_nt ∨ u ∈ cl := fun u => by
    have hm : u ∈ ((P1_nt ++ [w] ++ P3_nt ++ cl : List _) : Multiset _) := by
      rw [hpart_app]; exact Multiset.mem_coe.mpr (List.mem_finRange u)
    simpa [List.mem_append, or_assoc] using Multiset.mem_coe.mp hm
  refine ⟨wOps0, cOps0, wOpsI, cOpsI, hpls0_get 0 (by simp), hpls0_get 1 (by simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; dsimp only [wOpsI]
    by_cases h1 : u ∈ P1_nt
    · have hidx := List.idxOf_lt_length_of_mem h1
      rw [dif_pos h1, hpls1_get (2 * P1_nt.idxOf u) (by omega),
        (hL_get_gen P1_nt (P1_nt.idxOf u) hidx (by change 2 * _ < L1_pairs.length; omega) (by change 2 * _ + 1 < L1_pairs.length; omega)).1]
      simp only [List.getElem_idxOf]
    · rw [dif_neg h1]
      by_cases h3 : u ∈ P3_nt
      · have hidx := List.idxOf_lt_length_of_mem h3
        rw [dif_pos h3, hpls3_get (2 * P3_nt.idxOf u) (by omega),
          (hL_get_gen P3_nt (P3_nt.idxOf u) hidx (by change 2 * _ < L3_pairs.length; omega) (by change 2 * _ + 1 < L3_pairs.length; omega)).1]
        simp only [List.getElem_idxOf]
      · rw [dif_neg h3]
        by_cases huw : u = w
        · subst huw; simp [Function.comp_def]
        · rw [if_neg huw]; have huc : u ∈ cl := ((hmem_all u).resolve_left h1).resolve_left huw |>.resolve_left h3
          simp [(hcl_ops_nil u huc).1]
  · intro u; dsimp only [cOpsI]
    by_cases h1 : u ∈ P1_nt
    · have hidx := List.idxOf_lt_length_of_mem h1
      rw [dif_pos h1, hpls1_get (2 * P1_nt.idxOf u + 1) (by omega),
        (hL_get_gen P1_nt (P1_nt.idxOf u) hidx (by change 2 * _ < L1_pairs.length; omega) (by change 2 * _ + 1 < L1_pairs.length; omega)).2]
      simp only [List.getElem_idxOf]
    · rw [dif_neg h1]
      by_cases h3 : u ∈ P3_nt
      · have hidx := List.idxOf_lt_length_of_mem h3
        rw [dif_pos h3, hpls3_get (2 * P3_nt.idxOf u + 1) (by omega),
          (hL_get_gen P3_nt (P3_nt.idxOf u) hidx (by change 2 * _ < L3_pairs.length; omega) (by change 2 * _ + 1 < L3_pairs.length; omega)).2]
        simp only [List.getElem_idxOf]
      · rw [dif_neg h3]
        by_cases huw : u = w
        · subst huw; simp [Function.comp_def]
        · rw [if_neg huw]; have huc : u ∈ cl := ((hmem_all u).resolve_left h1).resolve_left huw |>.resolve_left h3
          simp [(hcl_ops_nil u huc).2]
  · intro u h1
    have hidx := List.idxOf_lt_length_of_mem h1
    have hm1 : ∀ p ∈ pls1[2 * P1_nt.idxOf u]'(by omega), p ∈ bag1 := fun p hp =>
      Multiset.mem_coe.mp (hpls1_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    have hm2 : ∀ p ∈ pls1[2 * P1_nt.idxOf u + 1]'(by omega), p ∈ bag1 := fun p hp =>
      Multiset.mem_coe.mp (hpls1_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    exact ⟨fun p hp => by simp only [wOpsI, dif_pos h1] at hp; exact hbag1_fac p (hm1 p hp),
      fun p hp => by simp only [cOpsI, dif_pos h1] at hp; exact hbag1_fac p (hm2 p hp)⟩
  · refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp only [wOpsI, dif_neg hw_not1, dif_neg hw_not3, ↓reduceIte] at hp
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl
    · simp only [cOpsI, dif_neg hw_not1, dif_neg hw_not3, ↓reduceIte] at hp
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; rfl
  · intro u h3
    have hn1 : u ∉ P1_nt := fun h => hdisj13 u h h3
    have hidx := List.idxOf_lt_length_of_mem h3
    have hm1 : ∀ p ∈ pls3[2 * P3_nt.idxOf u]'(by omega), p ∈ bag3 := fun p hp =>
      Multiset.mem_coe.mp (hpls3_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    have hm2 : ∀ p ∈ pls3[2 * P3_nt.idxOf u + 1]'(by omega), p ∈ bag3 := fun p hp =>
      Multiset.mem_coe.mp (hpls3_ms ▸ Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hp⟩))
    exact ⟨fun p hp => by simp only [wOpsI, dif_neg hn1, dif_pos h3] at hp; exact hbag3_fac p (hm1 p hp),
      fun p hp => by simp only [cOpsI, dif_neg hn1, dif_pos h3] at hp; exact hbag3_fac p (hm2 p hp)⟩
  · intro u huc
    have h1 : u ∉ P1_nt := fun h => hdisj1c u h huc
    have h3 : u ∉ P3_nt := fun h => hdisj3c u h huc
    have hnw : u ≠ w := fun h => hw_notc (h ▸ huc)
    simp [wOpsI, cOpsI, h1, h3, hnw]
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
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_coe, Multiset.sum_coe] at hp_g
    rw [← hp_g]
    have hcl_g : (cl.map g).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      have h1 : u ∉ P1_nt := fun h => hdisj1c u h hu
      have h3 : u ∉ P3_nt := fun h => hdisj3c u h hu
      have hnw : u ≠ w := fun h => hw_notc (h ▸ hu)
      simp [g, wOpsI, cOpsI, h1, h3, hnw])
    have hgw : g w = if fw = f then (b_cur[w.val + 1]'(by omega)).dF + (c_in[w.val + 1]'(by omega)).dF else 0 := by
      have hmc : ∀ (L : List S5Op), ((L.map (fun op => (op, fw))).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum =
          if fw = f then s5OpsDF L else 0 := by
        intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
          simp only [List.map_cons, List.sum_cons, s5OpsDF, ih]; split_ifs <;> omega
      simp only [g, wOpsI, cOpsI, dif_neg hw_not1, dif_neg hw_not3, ↓reduceIte, hmc, S5Item.dF]; split_ifs <;> omega
    have hflat_g : ∀ (L : List (Fin (M - 1))) (pls : List (List (S5Op × Fin 3)))
        (hnd : L.Nodup) (hlp : pls.length = 2 * L.length)
        (hget : ∀ u (hu : u ∈ L), g u = ((pls[2 * L.idxOf u]'(by have := List.idxOf_lt_length_of_mem hu; omega)).map
            (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum +
            ((pls[2 * L.idxOf u + 1]'(by have := List.idxOf_lt_length_of_mem hu; omega)).map
            (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum),
        (L.map g).sum = (pls.flatten.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum := by
      intro L pls hnd hlp hget
      let phi : List (S5Op × Fin 3) → ℕ := fun K => (K.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum
      have hfl : (pls.flatten.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum = (pls.map phi).sum := by
        clear * - ; induction pls with | nil => simp [phi] | cons a r ih =>
          simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]; rfl
      rw [hfl]
      have hL_of : (L.map g).sum = ∑ i : Fin L.length, (phi (pls[2 * i.val]'(by omega)) + phi (pls[2 * i.val + 1]'(by omega))) := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp)
        intro i hi _; simp only [List.getElem_map, List.getElem_ofFn]
        have hm : L[i]'(by simpa using hi) ∈ L := List.getElem_mem _
        have hidx : L.idxOf (L[i]'(by simpa using hi)) = i := List.Nodup.idxOf_getElem hnd i (by simpa using hi)
        simpa [hidx, phi] using hget _ hm
      rw [hL_of]
      have h2sum : ∀ (n : ℕ) (K : List ℕ) (hK : K.length = 2 * n),
          (∑ i : Fin n, (K[2 * i.val]'(by omega) + K[2 * i.val + 1]'(by omega))) = K.sum := by
        intro n; induction n with
        | zero => intro K hK; have := List.eq_nil_of_length_eq_zero hK; subst this; simp
        | succ n ihn =>
          intro K hK; cases K with | nil => simp at hK | cons a r1 => cases r1 with | nil => simp at hK; omega | cons b r2 =>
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
    have hP1_g := hflat_g P1_nt pls1 hnd1 (by omega) (fun u hu => by simp [g, wOpsI, cOpsI, hu])
    have hP3_g := hflat_g P3_nt pls3 hnd3 (by omega) (fun u hu => by
      have hn1 : u ∉ P1_nt := fun h => hdisj13 u h hu; simp [g, wOpsI, cOpsI, hn1, hu])
    have hms1 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls1_ms
    have hms3 := congrArg (fun m : Multiset (S5Op × Fin 3) => (m.map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) hpls3_ms
    simp only [Multiset.map_coe, Multiset.sum_coe] at hms1 hms3
    rw [hcl_g, add_zero, hgw, hP1_g, hP3_g, hms1, hms3]


private lemma s5_twoBin_lighter_last {α : Type*} (cost : α → ℕ) (l1 s1 l3 s3 : ℕ) :
    ∀ (L P1_in P3_in P1 P3 : List α),
      List.Pairwise (fun a b => cost a ≥ cost b) L →
      (∀ u ∈ P1_in, ∀ v ∈ L, cost v ≤ cost u) →
      (∀ u ∈ P3_in, ∀ v ∈ L, cost v ≤ cost u) →
      s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
        L P1_in P3_in = some (P1, P3) →
      (P1_in.length < P1.length →
        ∃ (x : α) (Q1 Q3 : List α), P1 = x :: Q1 ∧ (Q3 : Multiset α) ≤ (P3 : Multiset α) ∧
          (∀ u ∈ Q1 ++ Q3, cost x ≤ cost u) ∧
          ((Q1.map cost).sum ≤ (Q3.map cost).sum ∨
            ¬ (Q3.length + 1 ≤ l3 ∧ (Q3.map cost).sum + cost x ≤ s3))) ∧
      (P3_in.length < P3.length →
        ∃ (y : α) (Q1 Q3 : List α), P3 = y :: Q3 ∧ (Q1 : Multiset α) ≤ (P1 : Multiset α) ∧
          (∀ u ∈ Q1 ++ Q3, cost y ≤ cost u) ∧
          ((Q3.map cost).sum < (Q1.map cost).sum ∨
            ¬ (Q1.length + 1 ≤ l1 ∧ (Q1.map cost).sum + cost y ≤ s1))) := by
  intro L
  induction L with
  | nil =>
    intro P1_in P3_in P1 P3 _ _ _ h
    simp only [s5TwoBinRun, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨fun h => by omega, fun h => by omega⟩
  | cons a rest ih =>
    intro P1_in P3_in P1 P3 hpw h1ge h3ge hrun
    have hpw_r := (List.pairwise_cons.mp hpw).2
    have ha_ge := (List.pairwise_cons.mp hpw).1
    have h1ge_r : ∀ u ∈ P1_in, ∀ v ∈ rest, cost v ≤ cost u := fun u hu v hv => h1ge u hu v (by simp [hv])
    have h3ge_r : ∀ u ∈ P3_in, ∀ v ∈ rest, cost v ≤ cost u := fun u hu v hv => h3ge u hu v (by simp [hv])
    have h1ge_a : ∀ u ∈ a :: P1_in, ∀ v ∈ rest, cost v ≤ cost u := fun u hu v hv => by
      rcases List.mem_cons.mp hu with rfl | h; exact ha_ge v hv; exact h1ge_r u h v hv
    have h3ge_a : ∀ u ∈ a :: P3_in, ∀ v ∈ rest, cost v ≤ cost u := fun u hu v hv => by
      rcases List.mem_cons.mp hu with rfl | h; exact ha_ge v hv; exact h3ge_r u h v hv
    have hsub_run : ∀ (M A1 A3 B1 B3 : List α),
        s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
          M A1 A3 = some (B1, B3) →
        (A1 : Multiset α) ≤ (B1 : Multiset α) ∧ (A3 : Multiset α) ≤ (B3 : Multiset α) := by
      intro M; induction M with
      | nil => intro A1 A3 B1 B3 h; simp [s5TwoBinRun] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
      | cons x xs ihx =>
        intro A1 A3 B1 B3 h; simp only [s5TwoBinRun] at h
        split_ifs at h
        · rcases ihx _ _ _ _ h with ⟨h1, h3⟩; exact ⟨(Multiset.le_cons_self _ _).trans h1, h3⟩
        · rcases ihx _ _ _ _ h with ⟨h1, h3⟩; exact ⟨h1, (Multiset.le_cons_self _ _).trans h3⟩
        · rcases ihx _ _ _ _ h with ⟨h1, h3⟩; exact ⟨(Multiset.le_cons_self _ _).trans h1, h3⟩
        · rcases ihx _ _ _ _ h with ⟨h1, h3⟩; exact ⟨h1, (Multiset.le_cons_self _ _).trans h3⟩
    have hge_prev : ∀ u ∈ P1_in ++ P3_in, cost a ≤ cost u := fun u hu => by
      rcases List.mem_append.mp hu with h | h; exact h1ge u h a (by simp); exact h3ge u h a (by simp)
    simp only [s5TwoBinRun] at hrun
    by_cases hc1 : P1_in.length + 1 ≤ l1 ∧ (P1_in.map cost).sum + cost a ≤ s1
    · by_cases hc3 : P3_in.length + 1 ≤ l3 ∧ (P3_in.map cost).sum + cost a ≤ s3
      · simp only [hc1, hc3, and_self, ↓reduceIte] at hrun
        by_cases hle : (P1_in.map cost).sum ≤ (P3_in.map cost).sum
        · simp only [hle, decide_true, ↓reduceIte] at hrun
          rcases ih (a :: P1_in) P3_in P1 P3 hpw_r h1ge_a h3ge_r hrun with ⟨ih1, ih3⟩
          rcases hsub_run rest (a :: P1_in) P3_in P1 P3 hrun with ⟨hs1, hs3⟩
          refine ⟨fun hlt => ?_, ih3⟩
          by_cases hgt : (a :: P1_in).length < P1.length
          · exact ih1 hgt
          · have hcard : P1.length = (a :: P1_in).length := by
              have := Multiset.card_le_card hs1; simp at this hgt ⊢; omega
            have heq_ms : (a :: P1_in : Multiset α) = (P1 : Multiset α) :=
              Multiset.eq_of_le_of_card_le hs1 (by simp [hcard])
            have hrun_eq : P1 = a :: P1_in := by
              have hlen_le : ∀ (M A1 A3 B1 B3 : List α),
                  s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
                    M A1 A3 = some (B1, B3) → B1.length = A1.length → B1 = A1 := by
                intro M; induction M with
                | nil => intro A1 A3 B1 B3 h _; simp [s5TwoBinRun] at h; exact h.1.symm
                | cons x xs ihx =>
                  intro A1 A3 B1 B3 h hl; simp only [s5TwoBinRun] at h
                  split_ifs at h
                  · exfalso; have := Multiset.card_le_card (hsub_run xs (x :: A1) A3 B1 B3 h).1; simp at this; omega
                  · exact ihx _ _ _ _ h hl
                  · exfalso; have := Multiset.card_le_card (hsub_run xs (x :: A1) A3 B1 B3 h).1; simp at this; omega
                  · exact ihx _ _ _ _ h hl
              exact hlen_le rest (a :: P1_in) P3_in P1 P3 hrun hcard
            exact ⟨a, P1_in, P3_in, hrun_eq, hs3, hge_prev, Or.inl hle⟩
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte] at hrun
          rcases ih P1_in (a :: P3_in) P1 P3 hpw_r h1ge_r h3ge_a hrun with ⟨ih1, ih3⟩
          rcases hsub_run rest P1_in (a :: P3_in) P1 P3 hrun with ⟨hs1, hs3⟩
          refine ⟨ih1, fun hlt => ?_⟩
          by_cases hgt : (a :: P3_in).length < P3.length
          · exact ih3 hgt
          · have hcard : P3.length = (a :: P3_in).length := by
              have := Multiset.card_le_card hs3; simp at this hgt ⊢; omega
            have hrun_eq : P3 = a :: P3_in := by
              have hlen_le : ∀ (M A1 A3 B1 B3 : List α),
                  s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
                    M A1 A3 = some (B1, B3) → B3.length = A3.length → B3 = A3 := by
                intro M; induction M with
                | nil => intro A1 A3 B1 B3 h _; simp [s5TwoBinRun] at h; exact h.2.symm
                | cons x xs ihx =>
                  intro A1 A3 B1 B3 h hl; simp only [s5TwoBinRun] at h
                  split_ifs at h
                  · exact ihx _ _ _ _ h hl
                  · exfalso; have := Multiset.card_le_card (hsub_run xs A1 (x :: A3) B1 B3 h).2; simp at this; omega
                  · exact ihx _ _ _ _ h hl
                  · exfalso; have := Multiset.card_le_card (hsub_run xs A1 (x :: A3) B1 B3 h).2; simp at this; omega
              exact hlen_le rest P1_in (a :: P3_in) P1 P3 hrun hcard
            exact ⟨a, P1_in, P3_in, hrun_eq, hs1, hge_prev, Or.inl (by omega)⟩
      · simp only [hc1, hc3, and_false, ↓reduceIte] at hrun
        rcases ih (a :: P1_in) P3_in P1 P3 hpw_r h1ge_a h3ge_r hrun with ⟨ih1, ih3⟩
        rcases hsub_run rest (a :: P1_in) P3_in P1 P3 hrun with ⟨hs1, hs3⟩
        refine ⟨fun hlt => ?_, ih3⟩
        by_cases hgt : (a :: P1_in).length < P1.length
        · exact ih1 hgt
        · have hcard : P1.length = (a :: P1_in).length := by
            have := Multiset.card_le_card hs1; simp at this hgt ⊢; omega
          have hrun_eq : P1 = a :: P1_in := by
            have hlen_le : ∀ (M A1 A3 B1 B3 : List α),
                s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
                  M A1 A3 = some (B1, B3) → B1.length = A1.length → B1 = A1 := by
              intro M; induction M with
              | nil => intro A1 A3 B1 B3 h _; simp [s5TwoBinRun] at h; exact h.1.symm
              | cons x xs ihx =>
                intro A1 A3 B1 B3 h hl; simp only [s5TwoBinRun] at h
                split_ifs at h
                · exfalso; have := Multiset.card_le_card (hsub_run xs (x :: A1) A3 B1 B3 h).1; simp at this; omega
                · exact ihx _ _ _ _ h hl
                · exfalso; have := Multiset.card_le_card (hsub_run xs (x :: A1) A3 B1 B3 h).1; simp at this; omega
                · exact ihx _ _ _ _ h hl
            exact hlen_le rest (a :: P1_in) P3_in P1 P3 hrun hcard
          exact ⟨a, P1_in, P3_in, hrun_eq, hs3, hge_prev, Or.inr hc3⟩
    · by_cases hc3 : P3_in.length + 1 ≤ l3 ∧ (P3_in.map cost).sum + cost a ≤ s3
      · simp only [hc1, hc3, false_and, ↓reduceIte] at hrun
        rcases ih P1_in (a :: P3_in) P1 P3 hpw_r h1ge_r h3ge_a hrun with ⟨ih1, ih3⟩
        rcases hsub_run rest P1_in (a :: P3_in) P1 P3 hrun with ⟨hs1, hs3⟩
        refine ⟨ih1, fun hlt => ?_⟩
        by_cases hgt : (a :: P3_in).length < P3.length
        · exact ih3 hgt
        · have hcard : P3.length = (a :: P3_in).length := by
            have := Multiset.card_le_card hs3; simp at this hgt ⊢; omega
          have hrun_eq : P3 = a :: P3_in := by
            have hlen_le : ∀ (M A1 A3 B1 B3 : List α),
                s5TwoBinRun cost l1 s1 l3 s3 (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum))
                  M A1 A3 = some (B1, B3) → B3.length = A3.length → B3 = A3 := by
              intro M; induction M with
              | nil => intro A1 A3 B1 B3 h _; simp [s5TwoBinRun] at h; exact h.2.symm
              | cons x xs ihx =>
                intro A1 A3 B1 B3 h hl; simp only [s5TwoBinRun] at h
                split_ifs at h
                · exact ihx _ _ _ _ h hl
                · exfalso; have := Multiset.card_le_card (hsub_run xs A1 (x :: A3) B1 B3 h).2; simp at this; omega
                · exact ihx _ _ _ _ h hl
                · exfalso; have := Multiset.card_le_card (hsub_run xs A1 (x :: A3) B1 B3 h).2; simp at this; omega
            exact hlen_le rest P1_in (a :: P3_in) P1 P3 hrun hcard
          exact ⟨a, P1_in, P3_in, hrun_eq, hs1, hge_prev, Or.inr hc1⟩
      · rw [if_neg (fun h => hc1 h.1), if_neg hc1, if_neg hc3] at hrun; simp at hrun


private lemma s5_dm2_min_two_le_A {M p q t C0 K0 n0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hqt : q ≤ t) (hMt1 : M + 1 ≤ t) (hC0 : C0 = t - M)
    (cost : Fin (M - 1) → ℕ) (nt : List (Fin (M - 1))) (hnd : nt.Nodup)
    (hge2 : ∀ u ∈ nt, 2 ≤ cost u) (hlen : nt.length + n0 = M - 1)
    (hsum : (nt.map cost).sum + n0 + K0 = (p - 1) + (q - 1) + C0)
    {y1 y2 : Fin (M - 1)} (hy1 : y1 ∈ nt) (hy2 : y2 ∈ nt) (hne : y1 ≠ y2) :
    min (cost y1) (cost y2) ≤ C0 + p - 1 := by
  by_contra hgt
  have hm1 : ({y1, y2} : Multiset (Fin (M - 1))) ≤ (nt : Multiset (Fin (M - 1))) := by
    rw [Multiset.le_iff_count]; intro u
    have hndm := Multiset.coe_nodup.mpr hnd
    by_cases h1 : u = y1
    · subst h1; have hp := List.count_pos_iff.mpr hy1; simp [hne]; omega
    · by_cases h2 : u = y2
      · subst h2; have hp := List.count_pos_iff.mpr hy2; simp [Ne.symm hne]; omega
      · simp [h1, h2]
  rcases Multiset.le_iff_exists_add.mp hm1 with ⟨rem, hrem⟩
  have hrcard : rem.card = M - 3 - n0 := by
    have := congrArg Multiset.card hrem; simp at this; clear * - this hlen hM3; omega
  have hr2 : 2 * rem.card ≤ (rem.map cost).sum := by
    have hle : ∀ m : Multiset (Fin (M - 1)), (∀ u ∈ m, 2 ≤ cost u) → 2 * m.card ≤ (m.map cost).sum := by
      intro m; refine Multiset.induction_on m (by simp) (fun a s ih ha => ?_)
      simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
      have := ha a (by simp); have := ih (fun x hx => ha x (Multiset.mem_cons_of_mem hx)); omega
    exact hle rem (fun u hu => hge2 u (Multiset.mem_coe.mp (by rw [hrem]; exact Multiset.mem_add.mpr (Or.inr hu))))
  have hms_sum := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hrem
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_coe, Multiset.sum_coe] at hms_sum
  have hnt2 : 2 ≤ nt.length := by have := congrArg Multiset.card hrem; simp at this; omega
  clear * - hgt hms_sum hr2 hrcard hsum hlen hnt2 hC0 hqt hp2 hM3 hMt1; omega


private lemma s5_dm2_l2_cond_pure {hi0 hi1 hi2 k0 k1 k3 W0 W1 W3 u0 u1 u3 cl_len : ℕ}
    (hsum : hi0 + hi1 + hi2 = 2 * (k0 + k1 + k3) + (W0 + W1 + W3 + u0 + u1 + u3) + cl_len)
    (hside : (hi0 + hi1 = 2 * k1 ∧ hi0 % 2 = 0 ∧ hi1 % 2 = 0 ∧ W1 + u1 = 0 ∧ 1 ≤ W0 + W3 + u0 + u3) ∨
      (hi0 + hi2 = 2 * k3 ∧ hi0 % 2 = 0 ∧ hi2 % 2 = 0 ∧ W3 + u3 = 0 ∧ 1 ≤ W0 + W1 + u0 + u1) ∨
      (cl_len = 0 ∧ W0 + u0 = 0 ∧ hi1 % 2 = 0 ∧ W1 + u1 = 0 ∧ 2 * k1 ≤ hi0 + hi1 ∧ 2 * k3 + W3 + u3 + 1 ≤ hi0 + hi2 ∧ 1 ≤ W3 + u3) ∨
      (cl_len = 0 ∧ W0 + u0 = 0 ∧ hi2 % 2 = 0 ∧ W3 + u3 = 0 ∧ 2 * k3 ≤ hi0 + hi2 ∧ 2 * k1 + W1 + u1 + 1 ≤ hi0 + hi1 ∧ 1 ≤ W1 + u1)) :
    let lo0 := hi0 - (W0 + W1 + W3 + u0 + u1 + u3)
    let lo1 := hi1 - (W0 + W1 + u0 + u1 + cl_len)
    let lo2 := hi2 - (W0 + W3 + u0 + u3 + cl_len)
    (lo0 + 1) / 2 ≤ hi0 / 2 ∧
    (lo1 + 1) / 2 ≤ min (hi1 / 2) (k0 + k1) ∧
    (lo2 + 1) / 2 ≤ min (hi2 / 2) (k0 + k3) ∧
    (lo0 + 1) / 2 + (lo1 + 1) / 2 + (lo2 + 1) / 2 ≤ k0 + k1 + k3 ∧
    k0 + k1 + k3 ≤ hi0 / 2 + min (hi1 / 2) (k0 + k1) + min (hi2 / 2) (k0 + k3) := by
  rcases hside with h | h | h | h <;> omega


private lemma s5_dm2_preseed_two {M p q t C0 K0 n0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (_hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hC0 : C0 = t - M)
    (cost : Fin (M - 1) → ℕ) (nt : List (Fin (M - 1))) (hnd : nt.Nodup)
    (hge2 : ∀ u ∈ nt, 2 ≤ cost u) (hleB : ∀ u ∈ nt, cost u ≤ C0 + q - 1)
    (hlen : nt.length + n0 = M - 1)
    (hsum : (nt.map cost).sum + n0 + K0 = (p - 1) + (q - 1) + C0)
    {u1 u2 : Fin (M - 1)} (hu1 : u1 ∈ nt) (hu2 : u2 ∈ nt) (hne : u1 ≠ u2)
    (hrem_bd : ∀ v ∈ nt, v ≠ u1 → v ≠ u2 → cost v ≤ C0 + K0 + 1) :
    ∃ P1 P3 : List (Fin (M - 1)),
      (P1 : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      P1.length ≤ p - 1 ∧ (P1.map cost).sum ≤ C0 + p - 1 ∧
      P3.length ≤ q - 1 ∧ (P3.map cost).sum ≤ C0 + q - 1 ∧
      ((u1 ∈ P1 ∧ u2 ∈ P3) ∨ (u2 ∈ P1 ∧ u1 ∈ P3)) := by
  let a := if cost u1 ≤ cost u2 then u1 else u2
  let b := if cost u1 ≤ cost u2 then u2 else u1
  have hab_ne : a ≠ b := by dsimp only [a, b]; split_ifs <;> [exact hne; exact hne.symm]
  have ha_in : a ∈ nt := by dsimp only [a]; split_ifs <;> assumption
  have hb_in : b ∈ nt := by dsimp only [b]; split_ifs <;> assumption
  have ha_le_A : cost a ≤ C0 + p - 1 := by
    have hmin := s5_dm2_min_two_le_A hM3 hp2 hqt hMt1 hC0 cost nt hnd hge2 hlen hsum hu1 hu2 hne
    dsimp only [a]; split_ifs with h <;> omega
  have hb_le_B : cost b ≤ C0 + q - 1 := hleB b hb_in
  let rest := nt.filter (fun v => decide (v ≠ a ∧ v ≠ b))
  have hms_sp : (rest : Multiset (Fin (M - 1))) + ({a} : Multiset _) + ({b} : Multiset _) = (nt : Multiset _) := by
    apply Multiset.ext.mpr; intro x
    have hndm := Multiset.coe_nodup.mpr hnd
    simp only [rest, ← Multiset.filter_coe, Multiset.count_add, Multiset.count_filter,
      Multiset.count_singleton, Multiset.coe_count]
    by_cases hxa : x = a
    · subst hxa; simp [hab_ne, List.Nodup.count hnd, ha_in]
    · by_cases hxb : x = b
      · subst hxb; simp [Ne.symm hab_ne, List.Nodup.count hnd, hb_in]
      · simp [hxa, hxb]
  have hsound := s5TwoBinRun_sound cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1)
    (fun _ _ _ => true) rest [a] [b]
    (by simp; omega) (by simp; exact ha_le_A) (by simp; omega) (by simp; exact hb_le_B)
  cases hrun : s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) (fun _ _ _ => true) rest [a] [b] with
  | some res =>
    rcases res with ⟨P1, P3⟩
    rcases hsound.1 P1 P3 hrun with ⟨hms, hl1, hs1, hl3, hs3⟩
    have hsub_keep : ∀ (L A1 A3 B1 B3 : List (Fin (M - 1))),
        s5TwoBinRun cost (p - 1) (C0 + p - 1) (q - 1) (C0 + q - 1) (fun _ _ _ => true) L A1 A3 = some (B1, B3) →
        (A1 : Multiset (Fin (M - 1))) ≤ (B1 : Multiset (Fin (M - 1))) ∧
        (A3 : Multiset (Fin (M - 1))) ≤ (B3 : Multiset (Fin (M - 1))) := by
      intro L; induction L with
      | nil => intro A1 A3 B1 B3 h; simp [s5TwoBinRun] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨le_rfl, le_rfl⟩
      | cons x xs ih =>
        intro A1 A3 B1 B3 h; simp only [s5TwoBinRun] at h
        split_ifs at h
        · rcases ih _ _ _ _ h with ⟨h1, h3⟩; exact ⟨(Multiset.le_cons_self _ _).trans h1, h3⟩
        · rcases ih _ _ _ _ h with ⟨h1, h3⟩; exact ⟨(Multiset.le_cons_self _ _).trans h1, h3⟩
        · rcases ih _ _ _ _ h with ⟨h1, h3⟩; exact ⟨h1, (Multiset.le_cons_self _ _).trans h3⟩
    rcases hsub_keep rest [a] [b] P1 P3 hrun with ⟨haP1, hbP3⟩
    have ha_m : a ∈ P1 := Multiset.mem_coe.mp (Multiset.subset_of_le haP1 (by simp))
    have hb_m : b ∈ P3 := Multiset.mem_coe.mp (Multiset.subset_of_le hbP3 (by simp))
    refine ⟨P1, P3, by rw [hms]; simpa using hms_sp, hl1, hs1, hl3, hs3, ?_⟩
    dsimp only [a, b] at ha_m hb_m; split_ifs at ha_m hb_m
    · exact Or.inl ⟨ha_m, hb_m⟩
    · exact Or.inr ⟨ha_m, hb_m⟩
  | none =>
    exfalso
    rcases hsound.2 hrun with ⟨v, pref, suf, Q1, Q3, hsp, hms, hl1, hs1, hl3, hs3, hno1, hno3⟩
    have hv_rest : v ∈ rest := by rw [hsp]; simp
    have hv_f := List.mem_filter.mp hv_rest
    have hv_in : v ∈ nt := hv_f.1
    have hv_ne : v ≠ u1 ∧ v ≠ u2 := by
      have hne_ab : v ≠ a ∧ v ≠ b := by simpa using hv_f.2
      dsimp only [a, b] at hne_ab
      split_ifs at hne_ab
      · exact ⟨hne_ab.1, hne_ab.2⟩
      · exact ⟨hne_ab.2, hne_ab.1⟩
    have hcv_bd : cost v ≤ C0 + K0 + 1 := hrem_bd v hv_in hv_ne.1 hv_ne.2
    have hQ_le_nt : (Q1 : Multiset _) + (Q3 : Multiset _) + ({v} : Multiset _) ≤ (nt : Multiset _) := by
      have hpr : (pref : Multiset _) + ({v} : Multiset _) ≤ (rest : Multiset _) := by
        rw [hsp]; simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        rw [← add_assoc]; exact Multiset.le_add_right _ _
      calc (Q1 : Multiset _) + (Q3 : Multiset _) + {v}
          = (pref : Multiset _) + {v} + {a} + {b} := by rw [hms]; simp only [Multiset.coe_singleton]; abel
        _ ≤ (rest : Multiset _) + {a} + {b} := add_le_add (add_le_add hpr le_rfl) le_rfl
        _ = (nt : Multiset _) := hms_sp
    have hQ_len : Q1.length + Q3.length + 1 ≤ nt.length := by
      have := Multiset.card_le_card hQ_le_nt; simpa using this
    have hQ_sum : (Q1.map cost).sum + (Q3.map cost).sum + cost v ≤ (nt.map cost).sum := by
      rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := cost) hQ_le_nt) with ⟨r, hr⟩
      have := congrArg Multiset.sum hr; simp [Multiset.map_add, Multiset.sum_add] at this; omega
    have hQ1_ge2 : 2 * Q1.length ≤ (Q1.map cost).sum := by
      have h1 := list_length_mul_le_sum (L := Q1.map cost) (a := 2) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
        exact hge2 x (Multiset.mem_coe.mp (Multiset.subset_of_le hQ_le_nt (by simp [hx]))))
      simp at h1; omega
    have hQ3_ge2 : 2 * Q3.length ≤ (Q3.map cost).sum := by
      have h1 := list_length_mul_le_sum (L := Q3.map cost) (a := 2) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
        exact hge2 x (Multiset.mem_coe.mp (Multiset.subset_of_le hQ_le_nt (by simp [hx]))))
      simp at h1; omega
    have hC0_1 : 1 ≤ C0 := by clear * - hMt1 hC0; omega
    have hf1 : Q1.length = p - 1 ∨ C0 + p - 1 < (Q1.map cost).sum + cost v := by clear * - hl1 hno1; omega
    have hf3 : Q3.length = q - 1 ∨ C0 + q - 1 < (Q3.map cost).sum + cost v := by clear * - hl3 hno3; omega
    rcases hf1 with h1 | h1
    · rcases hf3 with h3 | h3
      · clear * - h1 h3 hQ_len hlen hMpq hM3; omega
      · clear * - h1 h3 hQ1_ge2 hQ_sum hsum hp2 hC0_1; omega
    · rcases hf3 with h3 | h3
      · clear * - h1 h3 hQ3_ge2 hQ_sum hsum hq3 hC0_1; omega
      · clear * - h1 h3 hQ_sum hsum hcv_bd hC0_1 hp2 hq3; omega


private lemma s5_dm2_W0pos_E3a_ge2 {M p q t K0 W0 b₁ c₁ cl_len : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hMt1 : M + 1 ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hK0_1 : cl_len + 1 ≤ K0) (hK0_W0 : 2 ≤ W0 → cl_len + 2 ≤ K0)
    (cost kfn W u1fn : Fin (M - 1) → ℕ) (nt P1_nt P3_nt : List (Fin (M - 1)))
    (hcost_e : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum)
    (hnt_pw : List.Pairwise (fun a b => cost a ≥ cost b) nt)
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u)
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hpart_len : P1_nt.length + P3_nt.length + cl_len = M - 1)
    (hW_tot : W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁)
    (hsum_all : (P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M))
    (hP1_len : P1_nt.length ≤ p - 1) (hP1_sum : (P1_nt.map cost).sum ≤ (t - M) + p - 1)
    (hrun : s5TwoBinRun cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) nt [] [] = some (P1_nt, P3_nt))
    (hP1_eq : (P1_nt.map cost).sum = (t - M) + p - 1 ∧ (P1_nt.map W).sum = 0 ∧ (P1_nt.map u1fn).sum = 0)
    (hP3_eq : (P3_nt.map cost).sum + K0 = q - 1)
    (hP3_2l : 2 * P3_nt.length ≤ (P3_nt.map cost).sum)
    (hP1_ge2 : 2 ≤ P1_nt.length) :
    ∃ Q1 Q3 : List (Fin (M - 1)),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      Q1.length ≤ p - 1 ∧ Q3.length ≤ q - 1 ∧
      (Q1.map cost).sum ≤ (t - M) + p - 1 ∧ (Q3.map cost).sum ≤ (t - M) + q - 1 ∧
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) ∧
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) := by
  rcases (s5_twoBin_lighter_last cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      nt [] [] P1_nt P3_nt hnt_pw (by simp) (by simp) hrun).1 (by simp; omega) with
    ⟨x, Q1, Q3, hP1_cons, hQ3_le, hge_x, hbr⟩
  have hQ1_ne : 1 ≤ Q1.length := by rw [hP1_cons] at hP1_ge2; simp at hP1_ge2; omega
  have hQ1_ge2 : 2 ≤ (Q1.map cost).sum := by
    cases hq1 : Q1 with | nil => simp [hq1] at hQ1_ne | cons a _ =>
      have ha : a ∈ nt := Multiset.mem_coe.mp (by rw [← hnt_ms, hP1_cons, hq1]; simp)
      have := hnt_ge2 a ha; simp only [List.map_cons, List.sum_cons]; omega
  have hQ3_ne_of_gt : (t - M) + K0 ≤ cost x → 1 ≤ Q3.length := by
    intro hcx_ge; by_contra h0; have hnil : Q3 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hbr; simp only [List.map_nil, List.sum_nil, zero_add] at hbr
    rcases hbr with hle | hno
    · omega
    · have hx_leB : cost x ≤ (t - M) + q - 1 := by
        rw [hP1_cons] at hP1_eq; simp at hP1_eq; clear * - hP1_eq hpq; omega
      exact hno ⟨by simp only [List.length_nil]; clear * - hq3; omega, hx_leB⟩
  have hcnt_lb : ∀ (B : ℕ), B ≤ cost x → 1 ≤ Q3.length →
      let m := Q1.length + Q3.length + 1
      3 ≤ m ∧ m * B + 2 * (M - 1 - m - cl_len) + K0 ≤ 3 * (t - M) + 2 * M - 2 := by
    intro B hB hQ3ne m
    have hm3 : 3 ≤ m := by dsimp only [m]; omega
    have hsub : (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) + ({x} : Multiset (Fin (M - 1))) ≤ (nt : Multiset (Fin (M - 1))) := by
      rw [← hnt_ms, hP1_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
      calc (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) + ({x} : Multiset (Fin (M - 1)))
          = ({x} : Multiset (Fin (M - 1))) + (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) := by abel
        _ ≤ ({x} : Multiset (Fin (M - 1))) + (Q1 : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) :=
            add_le_add le_rfl hQ3_le
    rcases Multiset.le_iff_exists_add.mp hsub with ⟨rem, hrem⟩
    have hrcard : rem.card = M - 1 - m - cl_len := by
      have h1 := congrArg Multiset.card hrem; have h2 := congrArg Multiset.card hnt_ms
      simp at h1 h2; dsimp only [m]; clear * - h1 h2 hpart_len; omega
    have hrem2 : 2 * rem.card ≤ (rem.map cost).sum := by
      have hle : ∀ s : Multiset (Fin (M - 1)), (∀ u ∈ s, 2 ≤ cost u) → 2 * s.card ≤ (s.map cost).sum := by
        intro s; refine Multiset.induction_on s (by simp) (fun a t ih ha => ?_)
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        have := ha a (by simp); have := ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz)); omega
      exact hle rem (fun u hu => hnt_ge2 u (Multiset.mem_coe.mp (by rw [hrem]; exact Multiset.mem_add.mpr (Or.inr hu))))
    have hQ13_ge : (Q1.length + Q3.length) * B ≤ (Q1.map cost).sum + (Q3.map cost).sum := by
      have h1 := list_length_mul_le_sum (L := (Q1 ++ Q3).map cost) (a := B) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩; exact le_trans hB (hge_x u hu))
      simp [List.map_append, List.sum_append] at h1; exact h1
    have hms_s := congrArg (fun s : Multiset (Fin (M - 1)) => (s.map cost).sum) hrem
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_coe, Multiset.sum_coe] at hms_s
    have hnt_s : (nt.map cost).sum = (P1_nt.map cost).sum + (P3_nt.map cost).sum := by
      have h := congrArg (fun s : Multiset (Fin (M - 1)) => (s.map cost).sum) hnt_ms
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h; exact h.symm
    have hmul_eq : m * B = (Q1.length + Q3.length) * B + B := by dsimp only [m]; rw [Nat.add_mul, one_mul]
    exact ⟨hm3, by clear * - hmul_eq hQ13_ge hB hrem2 hrcard hms_s hnt_s hsum_all hpq hqt hMt1 hM3; omega⟩
  have hcx_le : cost x ≤ (t - M) + K0 := by
    by_contra hgt
    rcases hcnt_lb ((t - M) + K0 + 1) (by omega) (hQ3_ne_of_gt (by omega)) with ⟨hm3, hbd⟩
    have hm_le : Q1.length + Q3.length + 1 + cl_len ≤ M - 1 := by
      have h1 := Multiset.card_le_card hQ3_le; rw [hP1_cons] at hpart_len; simp at h1 hpart_len; omega
    set m := Q1.length + Q3.length + 1
    set B := (t - M) + K0 + 1
    have hB2 : 2 ≤ B := by clear * - hMt1 hK0_1; omega
    have hmB1 : 3 * (B - 2) ≤ m * (B - 2) := Nat.mul_le_mul_right (B - 2) hm3
    have hmB2 : m * (B - 2) + 2 * m = m * B := by rw [Nat.mul_comm 2 m, ← Nat.mul_add]; congr 1; clear * - hB2; omega
    clear * - hmB1 hmB2 hbd hK0_1 hm_le hMt1 hM3; omega
  have hno_E3b' : ¬ ((t - M) + (q - 1 - (x :: P3_nt).length) = 2 * ((x :: P3_nt).map kfn).sum ∧ (t - M) % 2 = 1) := by
    intro hbad
    have hhc3' := hcost_e (x :: P3_nt)
    have hcx_eq : cost x = (t - M) + K0 ∧ (P3_nt.map W).sum = 0 ∧ (P3_nt.map u1fn).sum = 0 := by
      simp at hhc3' hbad; clear * - hbad hhc3' hP3_eq hcx_le hq3 hMt1; omega
    have hK0_ge2 : cl_len + 2 ≤ K0 := hK0_W0 (by clear * - hW_tot hP1_eq hcx_eq hb1 hc1; omega)
    rcases hcnt_lb ((t - M) + K0) (by omega) (hQ3_ne_of_gt (by omega)) with ⟨hm3, hbd⟩
    have hm_le : Q1.length + Q3.length + 1 + cl_len ≤ M - 1 := by
      have h1 := Multiset.card_le_card hQ3_le; rw [hP1_cons] at hpart_len; simp at h1 hpart_len; omega
    set m := Q1.length + Q3.length + 1
    set B := (t - M) + K0
    have hB2 : 2 ≤ B := by clear * - hMt1 hK0_ge2; omega
    have hmB1 : 3 * (B - 2) ≤ m * (B - 2) := Nat.mul_le_mul_right (B - 2) hm3
    have hmB2 : m * (B - 2) + 2 * m = m * B := by rw [Nat.mul_comm 2 m, ← Nat.mul_add]; congr 1; clear * - hB2; omega
    clear * - hmB1 hmB2 hbd hK0_ge2 hm_le hMt1 hM3; omega
  have hno_E3a' : ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) := by
    intro hbad; have hhc1' := hcost_e Q1
    have hcx2 : 2 ≤ cost x := hnt_ge2 x (Multiset.mem_coe.mp (by rw [← hnt_ms, hP1_cons]; simp))
    rw [hP1_cons] at hP1_eq; simp at hP1_eq; clear * - hbad hhc1' hP1_eq hcx2 hp2; omega
  exact ⟨Q1, x :: P3_nt, by rw [← hnt_ms, hP1_cons]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel,
    by rw [hP1_cons] at hP1_len; simp at hP1_len; omega,
    by simp; clear * - hP3_2l hP3_eq hK0_1 hq3; omega,
    by rw [hP1_cons] at hP1_sum; simp at hP1_sum; omega,
    by simp; clear * - hP3_eq hcx_le hq3 hMt1; omega, hno_E3a', hno_E3b'⟩


private lemma s5_dm2_W0pos_E3b_ge2 {M p q t K0 W0 b₁ c₁ cl_len : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hMt1 : M + 1 ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hK0_1 : cl_len + 1 ≤ K0) (hK0_W0 : 2 ≤ W0 → cl_len + 2 ≤ K0)
    (cost kfn W u1fn : Fin (M - 1) → ℕ) (nt P1_nt P3_nt : List (Fin (M - 1)))
    (hcost_e : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum)
    (hnt_pw : List.Pairwise (fun a b => cost a ≥ cost b) nt) (hnd_nt : nt.Nodup) (hnd3 : P3_nt.Nodup)
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u)
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hpart_len : P1_nt.length + P3_nt.length + cl_len = M - 1)
    (hW_tot : W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁)
    (hsum_all : (P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M))
    (hP3_len : P3_nt.length ≤ q - 1) (hP3_sum : (P3_nt.map cost).sum ≤ (t - M) + q - 1)
    (hrun : s5TwoBinRun cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) nt [] [] = some (P1_nt, P3_nt))
    (hP3_eq : (P3_nt.map cost).sum = (t - M) + q - 1 ∧ (P3_nt.map W).sum = 0 ∧ (P3_nt.map u1fn).sum = 0)
    (hP1_eq : (P1_nt.map cost).sum + K0 = p - 1)
    (hP1_2l : 2 * P1_nt.length ≤ (P1_nt.map cost).sum)
    (hP3_ge2 : 2 ≤ P3_nt.length) :
    ∃ Q1 Q3 : List (Fin (M - 1)),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      Q1.length ≤ p - 1 ∧ Q3.length ≤ q - 1 ∧
      (Q1.map cost).sum ≤ (t - M) + p - 1 ∧ (Q3.map cost).sum ≤ (t - M) + q - 1 ∧
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) ∧
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) := by
  rcases (s5_twoBin_lighter_last cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      nt [] [] P1_nt P3_nt hnt_pw (by simp) (by simp) hrun).2 (by simp; omega) with
    ⟨y, Q1, Q3, hP3_cons, hQ1_le, hge_y, hbr⟩
  have hQ3_ne : 1 ≤ Q3.length := by rw [hP3_cons] at hP3_ge2; simp at hP3_ge2; omega
  have hQ1_ne_of_gt : (t - M) + K0 ≤ cost y → 1 ≤ Q1.length := by
    intro hcy_ge; by_contra h0; have hnil : Q1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hbr; simp at hbr
    cases hq3c : Q3 with
    | nil => simp [hq3c] at hQ3_ne
    | cons z _ =>
      have hyz_ne : y ≠ z := by rw [hP3_cons, hq3c] at hnd3; exact fun h => (List.nodup_cons.mp hnd3).1 (by simp [h])
      have hmin := s5_dm2_min_two_le_A hM3 hp2 hqt hMt1 (K0 := K0 - cl_len) (n0 := cl_len) rfl cost nt hnd_nt hnt_ge2
        (by have := congrArg Multiset.card hnt_ms; simp at this; clear * - this hpart_len; omega)
        (by have h := congrArg (fun s : Multiset (Fin (M - 1)) => (s.map cost).sum) hnt_ms
            simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h; rw [← h]
            clear * - hsum_all hK0_1; omega)
        (Multiset.mem_coe.mp (by rw [← hnt_ms, hP3_cons]; simp))
        (Multiset.mem_coe.mp (by rw [← hnt_ms, hP3_cons, hq3c]; simp)) hyz_ne
      have hzy := hge_y z (by simp [hq3c])
      have hbr' := hbr (by clear * - hp2; omega)
      clear * - hbr' hmin hzy hp2; omega
  have hcnt_lb : ∀ (B : ℕ), B ≤ cost y → 1 ≤ Q1.length →
      let m := Q1.length + Q3.length + 1
      3 ≤ m ∧ m * B + 2 * (M - 1 - m - cl_len) + K0 ≤ 3 * (t - M) + 2 * M - 2 := by
    intro B hB hQ1ne m
    have hm3 : 3 ≤ m := by dsimp only [m]; omega
    have hsub : (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) + ({y} : Multiset (Fin (M - 1))) ≤ (nt : Multiset (Fin (M - 1))) := by
      rw [← hnt_ms, hP3_cons, ← Multiset.cons_coe, ← Multiset.singleton_add]
      calc (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) + ({y} : Multiset (Fin (M - 1)))
          = (Q1 : Multiset (Fin (M - 1))) + (({y} : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1)))) := by abel
        _ ≤ (P1_nt : Multiset (Fin (M - 1))) + (({y} : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1)))) :=
            add_le_add hQ1_le le_rfl
    rcases Multiset.le_iff_exists_add.mp hsub with ⟨rem, hrem⟩
    have hrcard : rem.card = M - 1 - m - cl_len := by
      have h1 := congrArg Multiset.card hrem; have h2 := congrArg Multiset.card hnt_ms
      simp at h1 h2; dsimp only [m]; clear * - h1 h2 hpart_len; omega
    have hrem2 : 2 * rem.card ≤ (rem.map cost).sum := by
      have hle : ∀ s : Multiset (Fin (M - 1)), (∀ u ∈ s, 2 ≤ cost u) → 2 * s.card ≤ (s.map cost).sum := by
        intro s; refine Multiset.induction_on s (by simp) (fun a t ih ha => ?_)
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
        have := ha a (by simp); have := ih (fun z hz => ha z (Multiset.mem_cons_of_mem hz)); omega
      exact hle rem (fun u hu => hnt_ge2 u (Multiset.mem_coe.mp (by rw [hrem]; exact Multiset.mem_add.mpr (Or.inr hu))))
    have hQ13_ge : (Q1.length + Q3.length) * B ≤ (Q1.map cost).sum + (Q3.map cost).sum := by
      have h1 := list_length_mul_le_sum (L := (Q1 ++ Q3).map cost) (a := B) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩; exact le_trans hB (hge_y u hu))
      simp [List.map_append, List.sum_append] at h1; exact h1
    have hms_s := congrArg (fun s : Multiset (Fin (M - 1)) => (s.map cost).sum) hrem
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_coe, Multiset.sum_coe] at hms_s
    have hnt_s : (nt.map cost).sum = (P1_nt.map cost).sum + (P3_nt.map cost).sum := by
      have h := congrArg (fun s : Multiset (Fin (M - 1)) => (s.map cost).sum) hnt_ms
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h; exact h.symm
    have hmul_eq : m * B = (Q1.length + Q3.length) * B + B := by dsimp only [m]; rw [Nat.add_mul, one_mul]
    exact ⟨hm3, by clear * - hmul_eq hQ13_ge hB hrem2 hrcard hms_s hnt_s hsum_all hpq hqt hMt1 hM3; omega⟩
  have hcy_le : cost y ≤ (t - M) + K0 := by
    by_contra hgt
    rcases hcnt_lb ((t - M) + K0 + 1) (by omega) (hQ1_ne_of_gt (by omega)) with ⟨hm3, hbd⟩
    have hm_le : Q1.length + Q3.length + 1 + cl_len ≤ M - 1 := by
      have h1 := Multiset.card_le_card hQ1_le; rw [hP3_cons] at hpart_len; simp at h1 hpart_len; omega
    set m := Q1.length + Q3.length + 1
    set B := (t - M) + K0 + 1
    have hB2 : 2 ≤ B := by clear * - hMt1 hK0_1; omega
    have hmB1 : 3 * (B - 2) ≤ m * (B - 2) := Nat.mul_le_mul_right (B - 2) hm3
    have hmB2 : m * (B - 2) + 2 * m = m * B := by rw [Nat.mul_comm 2 m, ← Nat.mul_add]; congr 1; clear * - hB2; omega
    clear * - hmB1 hmB2 hbd hK0_1 hm_le hMt1 hM3; omega
  have hno_E3a' : ¬ ((t - M) + (p - 1 - (y :: P1_nt).length) = 2 * ((y :: P1_nt).map kfn).sum ∧ (t - M) % 2 = 1) := by
    intro hbad; have hhc1' := hcost_e (y :: P1_nt)
    have hcy_eq : cost y = (t - M) + K0 ∧ (P1_nt.map W).sum = 0 ∧ (P1_nt.map u1fn).sum = 0 := by
      simp at hhc1' hbad; clear * - hbad hhc1' hP1_eq hcy_le hp2 hMt1; omega
    have hK0_ge2 : cl_len + 2 ≤ K0 := hK0_W0 (by clear * - hW_tot hP3_eq hcy_eq hb1 hc1; omega)
    rcases hcnt_lb ((t - M) + K0) (by omega) (hQ1_ne_of_gt (by omega)) with ⟨hm3, hbd⟩
    have hm_le : Q1.length + Q3.length + 1 + cl_len ≤ M - 1 := by
      have h1 := Multiset.card_le_card hQ1_le; rw [hP3_cons] at hpart_len; simp at h1 hpart_len; omega
    set m := Q1.length + Q3.length + 1
    set B := (t - M) + K0
    have hB2 : 2 ≤ B := by clear * - hMt1 hK0_ge2; omega
    have hmB1 : 3 * (B - 2) ≤ m * (B - 2) := Nat.mul_le_mul_right (B - 2) hm3
    have hmB2 : m * (B - 2) + 2 * m = m * B := by rw [Nat.mul_comm 2 m, ← Nat.mul_add]; congr 1; clear * - hB2; omega
    clear * - hmB1 hmB2 hbd hK0_ge2 hm_le hMt1 hM3; omega
  have hno_E3b' : ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) := by
    intro hbad; have hhc3' := hcost_e Q3
    have hcy2 : 2 ≤ cost y := hnt_ge2 y (Multiset.mem_coe.mp (by rw [← hnt_ms, hP3_cons]; simp))
    rw [hP3_cons] at hP3_eq; simp at hP3_eq; clear * - hbad hhc3' hP3_eq hcy2 hq3; omega
  exact ⟨y :: P1_nt, Q3, by rw [← hnt_ms, hP3_cons]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel,
    by simp; clear * - hP1_2l hP1_eq hK0_1 hp2; omega,
    by rw [hP3_cons] at hP3_len; simp at hP3_len; omega,
    by simp; clear * - hP1_eq hcy_le hp2 hMt1; omega,
    by rw [hP3_cons] at hP3_sum; simp at hP3_sum; omega, hno_E3a', hno_E3b'⟩


private lemma s5_dm2_W0pos_E3a_d00pos {M p q t K0 W0 b₁ c₁ cl_len : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hMt1 : M + 1 ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hK0_1 : cl_len + 1 ≤ K0) (hK0_W0 : W0 + cl_len ≤ K0)
    (cost kfn D W u1fn : Fin (M - 1) → ℕ) (nt P3_nt : List (Fin (M - 1))) (x : Fin (M - 1))
    (hcost_d : ∀ u : Fin (M - 1), cost u = 1 + D u + W u)
    (hcost_e : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum)
    (hnt_ge2 : ∀ u ∈ nt, 2 ≤ cost u)
    (hnt_ms : (x ::ₘ (P3_nt : Multiset (Fin (M - 1)))) = (nt : Multiset (Fin (M - 1))))
    (hpart_len : 1 + P3_nt.length + cl_len = M - 1)
    (hW_tot : W0 + W x + (P3_nt.map W).sum = b₁ + c₁)
    (hP1_eq : cost x = (t - M) + p - 1 ∧ W x = 0 ∧ u1fn x = 0)
    (hP3_eq : (P3_nt.map cost).sum + K0 = q - 1)
    (hP3_len : P3_nt.length ≤ q - 1) (hP3_2l : 2 * P3_nt.length ≤ (P3_nt.map cost).sum)
    (hE3a : (t - M) + (p - 2) = 2 * kfn x ∧ (t - M) % 2 = 1)
    (h2Dx : 2 * D x ≤ p + q + t - (2 * M + 1)) :
    ∃ Q1 Q3 : List (Fin (M - 1)),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) ∧
      Q1.length ≤ p - 1 ∧ Q3.length ≤ q - 1 ∧
      (Q1.map cost).sum ≤ (t - M) + p - 1 ∧ (Q3.map cost).sum ≤ (t - M) + q - 1 ∧
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) ∧
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) := by
  have hDx_eq : D x = (t - M) + p - 2 := by have := hcost_d x; clear * - this hP1_eq hp2 hMt1; omega
  have htight : p = 3 ∧ q = t := by
    have hhi1_odd : (p - 2) % 2 = 1 := by clear * - hE3a; omega
    clear * - h2Dx hDx_eq hqt hp2 hhi1_odd hMt1 hM4; omega
  rcases htight with ⟨hp3, hqt_eq⟩
  have hcx_eq : cost x = (t - M) + 2 := by have := hcost_d x; clear * - this hDx_eq hP1_eq hp3; omega
  by_cases hK0_ge3 : 3 ≤ K0 ∨ (2 ≤ K0 ∧ 1 ≤ (P3_nt.map W).sum + (P3_nt.map u1fn).sum)
  · exact ⟨[], x :: P3_nt, by rw [← hnt_ms]; simp, by simp,
      by simp; clear * - hP3_2l hP3_eq hK0_1 hq3; omega,
      by simp, by simp; clear * - hP3_eq hcx_eq hK0_ge3 hq3 hMt1; omega,
      by simp; clear * - hMt1; omega,
      by intro hbad; have hhc3' := hcost_e (x :: P3_nt); simp at hbad hhc3'
         clear * - hbad hhc3' hP3_eq hcx_eq hK0_ge3 hq3 hMt1; omega⟩
  · have hcl0 : cl_len = 0 := by
      by_contra hpos
      have hcl1 : cl_len = 1 := by clear * - hK0_ge3 hK0_1 hpos; omega
      have hK2 : K0 = 2 := by clear * - hK0_ge3 hK0_1 hcl1; omega
      have hW3z : (P3_nt.map W).sum = 0 := by clear * - hK0_ge3 hK2; omega
      have hW0_1 : W0 ≤ 1 := by clear * - hK0_W0 hK2 hcl1; omega
      clear * - hW_tot hP1_eq hW3z hW0_1 hb1 hc1; omega
    have hP3_len_M : P3_nt.length = M - 2 := by clear * - hpart_len hcl0 hM4; omega
    have hP3_ge2 : 2 ≤ P3_nt.length := by clear * - hP3_len_M hM4; omega
    rcases list_exists_min_by P3_nt (by intro h; rw [h] at hP3_ge2; simp at hP3_ge2) cost with ⟨jy, hjy, hmin_y⟩
    let y := P3_nt[jy]'hjy
    have hy_in : y ∈ P3_nt := List.getElem_mem hjy
    have h2cy : P3_nt.length * cost y ≤ (P3_nt.map cost).sum := by
      simpa using list_length_mul_le_sum (L := P3_nt.map cost) (a := cost y) (fun c hc => by
        rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
        rcases List.getElem_of_mem hu with ⟨i, hi, rfl⟩; exact hmin_y i hi)
    have hcy_lt : cost y < (t - M) + 2 := by
      by_contra hge
      have hmul1 : (M - 2) * ((t - M) + 2) ≤ P3_nt.length * cost y := by
        rw [hP3_len_M]; exact Nat.mul_le_mul_left (M - 2) (by omega)
      have hmul3 : (M - 2) * (t - M) + 2 * (M - 2) = (M - 2) * ((t - M) + 2) := by
        rw [Nat.mul_comm 2 (M - 2), ← Nat.mul_add]
      have hmul4 : 2 * (t - M) ≤ (M - 2) * (t - M) := Nat.mul_le_mul_right _ (by omega)
      clear * - h2cy hP3_eq hqt_eq hK0_1 hM4 hMt1 hmul1 hmul3 hmul4; omega
    let P3' := P3_nt.erase y
    have hP3_ms : (P3' : Multiset (Fin (M - 1))) + ({y} : Multiset (Fin (M - 1))) = (P3_nt : Multiset (Fin (M - 1))) := by
      dsimp only [P3']; rw [← Multiset.coe_erase, add_comm, Multiset.singleton_add]
      exact Multiset.cons_erase (Multiset.mem_coe.mpr hy_in)
    have hP3'_sum : (P3'.map cost).sum + cost y = (P3_nt.map cost).sum := by
      have h := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP3_ms
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
        Multiset.map_coe, Multiset.sum_coe] at h; exact h
    have hcy_ge2 : 2 ≤ cost y := hnt_ge2 y (Multiset.mem_coe.mp (by rw [← hnt_ms]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy_in)))
    have hP3'_len : P3'.length + 1 = P3_nt.length := by have := congrArg Multiset.card hP3_ms; simp at this; exact this
    exact ⟨[y], x :: P3', by rw [← hnt_ms, ← hP3_ms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]; abel,
      by simp; clear * - hp3; omega, by simp; clear * - hP3'_len hP3_len; omega,
      by simp; clear * - hcy_lt hp3; omega, by simp; clear * - hP3'_sum hP3_eq hcx_eq hcy_ge2 hK0_1 hq3 hMt1; omega,
      by intro hbad; have hhc1' := hcost_e [y]; simp at hbad hhc1'; clear * - hbad hhc1' hcy_lt hp3; omega,
      by intro hbad; have hhc3' := hcost_e (x :: P3'); simp at hbad hhc3'
         clear * - hbad hhc3' hP3'_sum hP3_eq hcx_eq hcy_ge2 hK0_1 hP3'_len hP3_len hq3 hMt1; omega⟩


private lemma s5_dm2_W0pos_E3_setup {M p q t b₁ c₁ eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (eb_int ec_int : List ℕ) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (D W cost u1fn kfn : Fin (M - 1) → ℕ) (k0 u0 W0 K0 : ℕ)
    (hD_eq : ∀ u : Fin (M - 1), D u = (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)
    (hW_eq : ∀ u : Fin (M - 1), W u = eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))
    (hcost_def : ∀ u : Fin (M - 1), cost u = 1 + D u + W u)
    (hu1_eq : ∀ u : Fin (M - 1), u1fn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hk_eq : ∀ u : Fin (M - 1), kfn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hk0_eq : k0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hu0_eq : u0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hW0_eq : W0 = eb0 + ec0) (hK0_eq : K0 = 2 * k0 + W0 + u0 + cl.length)
    (hcl_z : ∀ u ∈ cl, D u + W u = 0) :
    (∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
      (((L.map (fun u => (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter p_pred).length =
      (L.map (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter p_pred).length)).sum) ∧
    (∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum) ∧
    (P1_nt.length + P3_nt.length + cl.length = M - 1) ∧
    (W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁) ∧
    ((P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M)) := by
  have hop_pos := s5_op_df_ge1
  have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
    clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
  have hflat_flt : ∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
      (((L.map (fun u => (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter p_pred).length =
      (L.map (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter p_pred).length)).sum := by
    intro p_pred L; induction L with | nil => simp | cons a r ih =>
      rw [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]
  have hu_sp : ∀ u : Fin (M - 1), 2 * kfn u + u1fn u = D u := fun u => by
    have h1 := (s5_ops_split_le2 ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops) (fun op hop => by
      rcases List.mem_append.mp hop with h | h
      · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
      · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)).2
    rw [hk_eq u, hu1_eq u, hD_eq u, S5Item.dF, S5Item.dF, ← happ]; exact h1
  have h0_sp : 2 * k0 + u0 = (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
    have h1 := (s5_ops_split_le2 ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops) (fun op hop => by
      rcases List.mem_append.mp hop with h | h
      · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
      · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)).2
    rw [hk0_eq, hu0_eq, S5Item.dF, S5Item.dF, ← happ]; exact h1
  have hcost_e : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum := by
    intro L; induction L with | nil => simp | cons a r ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hcost_def a, ← hu_sp a, ih]; omega
  have hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart; simp at this; clear * - this; omega
  have hW1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
    conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
    congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
  have hW2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
    conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
    congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
  have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
      (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
  have hW_fr : ((List.finRange (M - 1)).map W).sum = eb_int.sum + ec_int.sum := by
    rw [List.map_congr_left (fun u _ => hW_eq u), hadd, hW1, hW2]
  have hD_fr : ((List.finRange (M - 1)).map D).sum =
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum +
      ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum := by
    rw [List.map_congr_left (fun u _ => hD_eq u), hadd]
  have hW_tot : W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁ := by
    have hcl_W : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; omega)
    have hp_W := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_W
    rw [hcl_W, add_zero, hW_fr] at hp_W
    clear * - hp_W hW0_eq heb_tot hec_tot; omega
  have hsum_all : (P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M) := by
    have hcl_c : (cl.map (fun u => D u + W u)).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hcl_z u hu)
    have hsp_b := s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c := s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hce : ∀ l : List (Fin (M - 1)), (l.map cost).sum = l.length + (l.map (fun u => D u + W u)).sum := by
      intro l; induction l with | nil => simp | cons a r ih => simp only [List.map_cons, List.sum_cons, List.length_cons, hcost_def a, ih]; omega
    have hp := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map (fun u => D u + W u)).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp
    rw [hcl_c, add_zero, hadd (List.finRange (M - 1)) D W, hD_fr, hW_fr] at hp
    rw [hce P1_nt, hce P3_nt]
    clear * - hp hsp_b hsp_c h0_sp hW0_eq hK0_eq heb_tot hec_tot hsum_f hpart_len hMt1 hp2 hq3 hM3; omega
  exact ⟨hflat_flt, hcost_e, hpart_len, hW_tot, hsum_all⟩


private def s5FullCap (b_cur c_in : List S5Item) : ℕ :=
  let A := (b_cur.headD ⟨3, []⟩).deg - 3
  let B := (c_in.headD ⟨3, []⟩).deg - 3
  let Es := ((b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)).foldr max 0
  let Ee := ((b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)).foldr max 0
  let ds := min A Es
  let de := min B Ee
  s5DcapInt b_cur c_in + ds + de + min (A - ds) (B - de)


private lemma s5e1_list_eq_of_le_sum (U V : List ℕ) (hUV : U.length = V.length)
    (hle : ∀ j (hj : j < U.length), U[j]'hj ≤ V[j]'(hUV ▸ hj)) (hs : U.sum = V.sum) :
    ∀ j (hj : j < U.length), U[j]'hj = V[j]'(hUV ▸ hj) := by
  induction U generalizing V with
  | nil => intro j hj; simp at hj
  | cons a r ih =>
    cases V with
    | nil => simp at hUV
    | cons b s =>
      have h0 : a ≤ b := hle 0 (by simp)
      have hsum_le : ∀ (X Y : List ℕ) (hXY : X.length = Y.length),
          (∀ k (hk : k < X.length), X[k]'hk ≤ Y[k]'(by clear * - hXY hk; omega)) → X.sum ≤ Y.sum := by
        intro X; induction X with
        | nil => intro Y h _; cases Y with | nil => simp | cons _ _ => simp at h
        | cons x xs ihx =>
          intro Y h hxy; cases Y with | nil => simp at h | cons y ys =>
            have hx := hxy 0 (by simp)
            have hy := ihx ys (by simp at h; omega) (fun k hk => hxy (k + 1) (by simp; omega))
            simp at hx ⊢; omega
      have hrs := hsum_le r s (by simp at hUV; omega) (fun k hk => hle (k + 1) (by simp; omega))
      simp only [List.sum_cons] at hs
      intro j hj; cases j with
      | zero => simp; omega
      | succ k => exact ih s (by simp at hUV; omega) (fun t ht => hle (t + 1) (by simp; omega)) (by omega) k (by simp at hj; omega)


private lemma s5_diag_fullCap_alloc {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hfc : sr ≤ s5FullCap b_cur c_in) :
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) ∧
      (0 < d_00 → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) ≤ d_end ∧ ec_int[i]'(hecl.symm ▸ hi) ≤ d_start) ∧
      (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in → d_00 = 0) ∧
      d_start ≤ min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
        (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.2.deg - x.1.deg)).foldr max 0) ∧
      d_end ≤ min ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3)
        (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.1.deg - x.2.deg)).foldr max 0) ∧
      d_int.sum ≤ s5DcapInt b_cur c_in ∧
      (0 < d_00 → d_int.sum = s5DcapInt b_cur c_in ∧
        d_start = min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
          (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.2.deg - x.1.deg)).foldr max 0) ∧
        d_end = min ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3)
          (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.1.deg - x.2.deg)).foldr max 0)) := by
  have hb_cons : b_cur = (b_cur[0]'(s5_lt0_len hblen hM3)) :: b_cur.tail := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hc_cons : c_in = (c_in[0]'(s5_lt0_len hclen hM3)) :: c_in.tail := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by
    cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
  have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by
    cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
  have hcaps_len : (s5DiagCaps b_cur c_in).length = M - 1 := by simp [s5DiagCaps, hblen, hclen]
  have hcaps_get : ∀ i (hi : i < M - 1),
      (s5DiagCaps b_cur c_in)[i]'(by omega) =
        min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := fun i hi => by
    simp only [s5DiagCaps, List.getElem_map, List.getElem_zip, List.getElem_tail]
  have hcaps_sum : (s5DiagCaps b_cur c_in).sum = s5DcapInt b_cur c_in := rfl
  let L_ec := (b_cur.tail.zip c_in.tail).map (fun p => p.2.deg - p.1.deg)
  let L_eb := (b_cur.tail.zip c_in.tail).map (fun p => p.1.deg - p.2.deg)
  have hL_ec_ne : L_ec ≠ [] := by
    intro h; have := congrArg List.length h; simp [L_ec, hblen, hclen] at this; omega
  have hL_eb_ne : L_eb ≠ [] := by
    intro h; have := congrArg List.length h; simp [L_eb, hblen, hclen] at this; omega
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_ec).2.resolve_left hL_ec_ne) with ⟨ks, hks_lt, hks_eq⟩
  rcases List.mem_iff_getElem.mp ((s5e1_list_foldr_max_ge L_eb).2.resolve_left hL_eb_ne) with ⟨ke, hke_lt, hke_eq⟩
  have hks_m : ks < M - 1 := by simp [L_ec, hblen, hclen] at hks_lt; omega
  have hke_m : ke < M - 1 := by simp [L_eb, hblen, hclen] at hke_lt; omega
  let Es := L_ec.foldr max 0
  let Ee := L_eb.foldr max 0
  have hks_v : (c_in[ks + 1]'(by omega)).deg - (b_cur[ks + 1]'(by omega)).deg = Es := by
    simpa [L_ec, Es, List.getElem_tail] using hks_eq
  have hke_v : (b_cur[ke + 1]'(by omega)).deg - (c_in[ke + 1]'(by omega)).deg = Ee := by
    simpa [L_eb, Ee, List.getElem_tail] using hke_eq
  have hle_Es : ∀ i (hi : i < M - 1), (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ≤ Es := by
    intro i hi
    have hmem : (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∈ L_ec :=
      List.mem_iff_getElem.mpr ⟨i, by simp [L_ec, hblen, hclen]; omega, by simp [L_ec, List.getElem_tail]⟩
    exact (s5e1_list_foldr_max_ge L_ec).1 _ hmem
  have hle_Ee : ∀ i (hi : i < M - 1), (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ≤ Ee := by
    intro i hi
    have hmem : (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg ∈ L_eb :=
      List.mem_iff_getElem.mpr ⟨i, by simp [L_eb, hblen, hclen]; omega, by simp [L_eb, List.getElem_tail]⟩
    exact (s5e1_list_foldr_max_ge L_eb).1 _ hmem
  let A := (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3
  let B := (c_in[0]'(s5_lt0_len hclen hM3)).deg - 3
  let sr_int := min sr (s5DcapInt b_cur c_in)
  rcases s5e1_list_cap_alloc (s5DiagCaps b_cur c_in) sr_int (by rw [hcaps_sum]; exact Nat.min_le_right _ _) with
    ⟨d_int, hdil, hd_le, hd_sum⟩
  let rem := sr - sr_int
  let ds_cap := min A Es
  let de_cap := min B Ee
  let d_start := min rem ds_cap
  let d_end := min (rem - d_start) de_cap
  let d_00 := rem - d_start - d_end
  have hfc' : sr ≤ s5DcapInt b_cur c_in + ds_cap + de_cap + min (A - ds_cap) (B - de_cap) := by
    dsimp only [s5FullCap] at hfc; rw [hhd_b, hhd_c] at hfc; exact hfc
  have hd00_bd : d_00 ≤ min (A - ds_cap) (B - de_cap) := by
    dsimp only [d_00, d_end, d_start, rem, sr_int] at *
    clear * - hfc'; omega
  let eb0 := A - d_00 - d_start
  let ec0 := B - d_00 - d_end
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len; omega) - (if i.val = ke then d_end else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2 - d_int[i.val]'(by clear * - hdil hcaps_len; omega) - (if i.val = ks then d_start else 0))
  have hdi_full : 0 < rem → ∀ i (hi : i < M - 1),
      d_int[i]'(by clear * - hdil hcaps_len hi; omega) = min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
    intro hrem i hi
    have hsr_ge : s5DcapInt b_cur c_in ≤ sr := by dsimp only [rem, sr_int] at hrem; clear * - hrem; omega
    have hsum_eq : d_int.sum = (s5DiagCaps b_cur c_in).sum := by rw [hd_sum, hcaps_sum]; dsimp only [sr_int]; clear * - hsr_ge; omega
    rw [← hcaps_get i hi]
    exact s5e1_list_eq_of_le_sum d_int (s5DiagCaps b_cur c_in) (by clear * - hdil hcaps_len; omega)
      (fun j hj => hd_le j (by clear * - hdil hcaps_len hj; omega)) hsum_eq i (by clear * - hdil hcaps_len hi; omega)
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil hcaps_len hi; omega) + (if i = ke then d_end else 0) + eb_int[i]'(by simp [eb_int]; exact hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(by clear * - hdil hcaps_len hi; omega) + (if i = ks then d_start else 0) + ec_int[i]'(by simp [ec_int]; exact hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := by
    intro i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    have hdi_le : d_int[i]'(by clear * - hdil hcaps_len hi; omega) ≤ min ((b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg - 2) ((c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg - 2) := by
      rw [← hcaps_get i hi]; exact hd_le i (by clear * - hcaps_len hi; omega)
    simp only [eb_int, ec_int, List.getElem_ofFn]
    constructor
    · split_ifs with hke
      · subst hke
        by_cases hrem : 0 < rem
        · have hdi := hdi_full hrem i hi
          have hde_le : d_end ≤ Ee := by dsimp only [d_end, de_cap]; clear * - ; omega
          clear * - hbi2 hci2 hdi hke_v hde_le; omega
        · have hde0 : d_end = 0 := by dsimp only [d_end, d_start]; clear * - hrem; omega
          clear * - hbi2 hdi_le hde0; omega
      · clear * - hbi2 hdi_le; omega
    · split_ifs with hks
      · subst hks
        by_cases hrem : 0 < rem
        · have hdi := hdi_full hrem i hi
          have hds_le : d_start ≤ Es := by dsimp only [d_start, ds_cap]; clear * - ; omega
          clear * - hbi2 hci2 hdi hks_v hds_le; omega
        · have hds0 : d_start = 0 := by dsimp only [d_start]; clear * - hrem; omega
          clear * - hci2 hdi_le hds0; omega
      · clear * - hci2 hdi_le; omega
  have hd00_le_A : d_00 + d_start ≤ A := by
    have h1 : d_00 ≤ A - ds_cap := le_trans hd00_bd (Nat.min_le_left _ _)
    have h2 : d_start ≤ ds_cap := Nat.min_le_right _ _
    have h3 : ds_cap ≤ A := Nat.min_le_left _ _
    clear * - h1 h2 h3; omega
  have hd00_le_B : d_00 + d_end ≤ B := by
    have h1 : d_00 ≤ B - de_cap := le_trans hd00_bd (Nat.min_le_right _ _)
    have h2 : d_end ≤ de_cap := Nat.min_le_right _ _
    have h3 : de_cap ≤ B := Nat.min_le_left _ _
    clear * - h1 h2 h3; omega
  have hsum_arith : ∀ (x0 x1 x2 xs ebs hd_deg tl_sum tot_sum M0 sr0 : ℕ),
      3 ≤ M0 → 3 ≤ hd_deg → x0 + x1 + x2 + xs = sr0 → x0 + x1 ≤ hd_deg - 3 →
      2 * (M0 - 1) + xs + x2 + ebs = tl_sum → tot_sum = hd_deg + tl_sum →
      (hd_deg - 3 - x0 - x1) + ebs + (2 * M0 + 1) + sr0 = tot_sum := by
    clear * - ; intro x0 x1 x2 xs ebs hd_deg tl_sum tot_sum M0 sr0 hM3 hhd htot hle ht hsp; omega
  have htot_sr : d_00 + d_start + d_end + d_int.sum = sr := by
    dsimp only [d_00, d_end, d_start, rem, sr_int]; rw [hd_sum]; clear * - hfc'; omega
  have hbsum : eb0 + eb_int.sum + (2 * M + 1) + sr = (b_cur.map S5Item.deg).sum :=
    hsum_arith d_00 d_start d_end d_int.sum eb_int.sum (b_cur[0]'(s5_lt0_len hblen hM3)).deg
      (b_cur.tail.map S5Item.deg).sum (b_cur.map S5Item.deg).sum M sr hM3 hb0 htot_sr hd00_le_A
      (s5_sum_tail_deg_eq (M - 1) b_cur.tail d_int eb_int ke d_end
        (by simp [hblen]) (by clear * - hdil hcaps_len; omega) (by simp [eb_int]) hke_m
        (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1))
      (s5e1_map_deg_sum_cons b_cur (by clear * - hblen hM3; omega))
  have hcsum : ec0 + ec_int.sum + (2 * M + 1) + sr = (c_in.map S5Item.deg).sum :=
    hsum_arith d_00 d_end d_start d_int.sum ec_int.sum (c_in[0]'(s5_lt0_len hclen hM3)).deg
      (c_in.tail.map S5Item.deg).sum (c_in.map S5Item.deg).sum M sr hM3 hc0 (by clear * - htot_sr; omega) hd00_le_B
      (s5_sum_tail_deg_eq (M - 1) c_in.tail d_int ec_int ks d_start
        (by simp [hclen]) (by clear * - hdil hcaps_len; omega) (by simp [ec_int]) hks_m
        (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2))
      (s5e1_map_deg_sum_cons c_in (by clear * - hclen hM3; omega))
  refine ⟨d_00, d_start, d_end, ⟨ks, hks_m⟩, ⟨ke, hke_m⟩, d_int, eb_int, ec_int, eb0, ec0,
    by clear * - hdil hcaps_len; omega, by simp [eb_int], by simp [ec_int], htot_sr, ?_, ?_, hpt,
    by clear * - hbsum hsum1; omega, by clear * - hcsum hsum1 hsum2; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [eb0, A] at hd00_le_A ⊢; clear * - hd00_le_A hb0; omega
  · dsimp only [ec0, B] at hd00_le_B ⊢; clear * - hd00_le_B hc0; omega
  · intro hds hde heq
    have hk : ks = ke := congrArg Fin.val heq
    subst hk
    have hEs : 0 < Es := lt_of_lt_of_le hds (le_trans (Nat.min_le_right rem ds_cap) (Nat.min_le_right A Es))
    have hEe : 0 < Ee := lt_of_lt_of_le hde (le_trans (Nat.min_le_right (rem - d_start) de_cap) (Nat.min_le_right B Ee))
    clear * - hks_v hke_v hEs hEe; omega
  · intro hpos i hi
    have hrem : 0 < rem :=
      (by clear * - ; intro r a b h; omega : ∀ r a b : ℕ, 0 < (r - min r a - min (r - min r a) b) + min r a + min (r - min r a) b → 0 < r)
        rem ds_cap de_cap hpos
    have hdi := hdi_full hrem i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    simp only [eb_int, ec_int, List.getElem_ofFn]
    clear * - hdi hbi2 hci2; omega
  · intro hd00 i hi
    have hrem : 0 < rem :=
      (by clear * - ; intro r a b h; omega : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → 0 < r)
        rem ds_cap de_cap hd00
    have hdi := hdi_full hrem i hi
    have hbi2 : 2 ≤ (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg := hb2 _ (List.getElem_mem _)
    have hci2 : 2 ≤ (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg := hc2 _ (List.getElem_mem _)
    have h1 : d_00 ≤ A - ds_cap := le_trans hd00_bd (Nat.min_le_left _ _)
    have h2 : d_00 ≤ B - de_cap := le_trans hd00_bd (Nat.min_le_right _ _)
    have hmin_sat : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → min r a = a ∧ min (r - min r a) b = b := by
      clear * - ; intro r a b h; omega
    have hds_c : d_start = ds_cap := (hmin_sat rem ds_cap de_cap hd00).1
    have hde_c : d_end = de_cap := (hmin_sat rem ds_cap de_cap hd00).2
    have hmin_r : ∀ x y z : ℕ, 0 < z → z ≤ x - min x y → min x y = y := by clear * - ; intro x y z h1 h2; omega
    have hds_eq : d_start = Es := hds_c.trans (hmin_r A Es d_00 hd00 h1)
    have hde_eq : d_end = Ee := hde_c.trans (hmin_r B Ee d_00 hd00 h2)
    have hb_le := hle_Ee i hi; have hc_le := hle_Es i hi
    simp only [eb_int, ec_int, List.getElem_ofFn]
    exact ⟨(by clear * - ; intro b c di de ee x h1 h2 h3 h4 h5; omega :
        ∀ b c di de ee x : ℕ, di = min (b - 2) (c - 2) → 2 ≤ b → 2 ≤ c → de = ee → b - c ≤ ee →
          b - 2 - di - x ≤ de)
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg
        (d_int[i]'(by clear * - hdil hcaps_len hi; omega)) d_end Ee (if i = ke then d_end else 0)
        hdi hbi2 hci2 hde_eq hb_le,
      (by clear * - ; intro b c di ds es x h1 h2 h3 h4 h5; omega :
        ∀ b c di ds es x : ℕ, di = min (b - 2) (c - 2) → 2 ≤ b → 2 ≤ c → ds = es → c - b ≤ es →
          c - 2 - di - x ≤ ds)
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg
        (d_int[i]'(by clear * - hdil hcaps_len hi; omega)) d_start Es (if i = ks then d_start else 0)
        hdi hbi2 hci2 hds_eq hc_le⟩
  · intro hend
    dsimp only [s5EndCap] at hend; rw [hhd_b, hhd_c] at hend
    exact (by clear * - ; intro s d a b h; omega :
      ∀ s d a b : ℕ, s ≤ d + (a + b) →
        (s - min s d) - min (s - min s d) a - min ((s - min s d) - min (s - min s d) a) b = 0)
      sr (s5DcapInt b_cur c_in) ds_cap de_cap hend
  · exact Nat.min_le_right rem ds_cap
  · exact Nat.min_le_right (rem - d_start) de_cap
  · rw [hd_sum]; exact Nat.min_le_right sr (s5DcapInt b_cur c_in)
  · intro hd00
    have hmin_sat : ∀ r a b : ℕ, 0 < r - min r a - min (r - min r a) b → min r a = a ∧ min (r - min r a) b = b ∧ 0 < r := by
      clear * - ; intro r a b h; omega
    rcases hmin_sat rem ds_cap de_cap hd00 with ⟨hds_c, hde_c, hrem⟩
    exact ⟨by rw [hd_sum]; dsimp only [rem, sr_int] at hrem ⊢; clear * - hrem; omega, hds_c, hde_c⟩


private lemma s5_diag_M3_hub_swap (b_cur c_in : List S5Item) {sr b₁ c₁ : ℕ}
    (hblen : b_cur.length = 3) (hclen : c_in.length = 3)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(by omega)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(by omega)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = 7 + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsrb : sr ≤ b₁) (hsrc : sr ≤ c₁)
    (hsort : ((c_in[1]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg ∧
              (c_in[2]'(by omega)).deg ≤ (c_in[0]'(by omega)).deg) ∨
             ((b_cur[1]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg ∧
              (b_cur[2]'(by omega)).deg ≤ (b_cur[0]'(by omega)).deg)) :
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin 2)
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = 2) (hebl : eb_int.length = 2) (hecl : ec_int.length = 2),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg ∧
      (∀ i (hi : i < 2),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧
      ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < 2),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
  have hfc : sr ≤ s5FullCap b_cur c_in := by
    rcases List.length_eq_three.mp hblen with ⟨b0, b1, b2, rfl⟩
    rcases List.length_eq_three.mp hclen with ⟨c0, c1, c2, rfl⟩
    have hb1_2 : 2 ≤ b1.deg := hb2 b1 (by simp); have hb2_2 : 2 ≤ b2.deg := hb2 b2 (by simp)
    have hc1_2 : 2 ≤ c1.deg := hc2 c1 (by simp); have hc2_2 : 2 ≤ c2.deg := hc2 c2 (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum1 hsum2
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hb0 hc0 hsort
    simp only [s5FullCap, s5DcapInt, List.headD_cons, List.tail_cons,
      List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.foldr_cons, List.foldr_nil, add_zero]
    set d1 := min (b1.deg - 2) (c1.deg - 2)
    set d2 := min (b2.deg - 2) (c2.deg - 2)
    set A := b0.deg - 3; set B := c0.deg - 3
    set Es := max (c1.deg - b1.deg) (max (c2.deg - b2.deg) 0)
    set Ee := max (b1.deg - c1.deg) (max (b2.deg - c2.deg) 0)
    set ds := min A Es; set de := min B Ee
    have hkey : d1 + d2 + ds + de + min (A - ds) (B - de) = d1 + d2 + min (A + de) (B + ds) := by
      have hds : ds ≤ A := Nat.min_le_left _ _; have hde : de ≤ B := Nat.min_le_left _ _
      clear * - hds hde; omega
    rw [hkey]
    have hEs1 : c1.deg - b1.deg ≤ Es := le_max_left _ _
    have hEs2 : c2.deg - b2.deg ≤ Es := le_trans (le_max_left _ _) (le_max_right _ _)
    have hEe1 : b1.deg - c1.deg ≤ Ee := le_max_left _ _
    have hEe2 : b2.deg - c2.deg ≤ Ee := le_trans (le_max_left _ _) (le_max_right _ _)
    have hds_c : ds = A ∨ ds = Es := min_choice A Es
    have hde_c : de = B ∨ de = Ee := min_choice B Ee
    have hd1_c : d1 = b1.deg - 2 ∨ d1 = c1.deg - 2 := min_choice _ _
    have hd2_c : d2 = b2.deg - 2 ∨ d2 = c2.deg - 2 := min_choice _ _
    have hA_def : A = b0.deg - 3 := rfl; have hB_def : B = c0.deg - 3 := rfl
    have h1 : sr ≤ d1 + d2 + A + de := by
      rcases hde_c with hde | hde <;> rcases hd1_c with hd1 | hd1 <;> rcases hd2_c with hd2 | hd2 <;>
        (clear * - hb0 hc0 hb1_2 hb2_2 hc1_2 hc2_2 hsum1 hsum2 hsrb hsrc hsort hA_def hB_def hde hd1 hd2 hEe1 hEe2; omega)
    have h2 : sr ≤ d1 + d2 + B + ds := by
      rcases hds_c with hds | hds <;> rcases hd1_c with hd1 | hd1 <;> rcases hd2_c with hd2 | hd2 <;>
        (clear * - hb0 hc0 hb1_2 hb2_2 hc1_2 hc2_2 hsum1 hsum2 hsrb hsrc hsort hA_def hB_def hds hd1 hd2 hEs1 hEs2; omega)
    clear * - h1 h2; omega
  rcases s5_diag_fullCap_alloc b_cur c_in le_rfl hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hfc with
    ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, _, _, _, _, _, _⟩
  exact ⟨d_00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩


private lemma s5_hub_swap_b_resat_W0 {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hb1 : 1 ≤ b₁) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (c_in[1]'(by omega)).deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
        (c_in[2]'(by omega)).deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg))
    (u : Fin (M - 1)) (hbu3 : 3 ≤ (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg)
    (hbu_le_0 : (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg) :
    let b_sw := (b_cur.set 0 (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt))).set (u.val + 1) (b_cur[0]'(s5_lt0_len hblen hM3))
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      b_sw.length = M ∧ (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) ∧
      b_sw[0]'(by simp [b_sw, hblen]; omega) = b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt) ∧
      b_sw[u.val + 1]'(by simp [b_sw, hblen]; omega) = b_cur[0]'(s5_lt0_len hblen hM3) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 → b_sw[i]'(by simp [b_sw, hblen]; omega) = b_cur[i]'(by omega)) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_sw[0]'(by simp [b_sw, hblen]; omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_sw[i + 1]'(by simp [b_sw, hblen]; omega)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (d_00 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0) ∧
      (0 < d_00 + d_end → eb_int[u.val]'(hebl.symm ▸ u.isLt) = 0 ∨ ec_int[u.val]'(hecl.symm ▸ u.isLt) = 0) ∧
      (M = 3 → 0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) := by
  intro b_sw
  by_cases hM3_eq : M = 3
  · subst hM3_eq
    rcases hsr.2 rfl with ⟨hsrb, hsrc, hc10, hc20⟩
    have hbsw_len : b_sw.length = 3 := by simp [b_sw, hblen]
    have hbsw_0 : b_sw[0]'(by omega) = b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt) := by
      dsimp only [b_sw]; rw [List.getElem_set_ne (by omega), List.getElem_set_self]
    have hbsw_k : b_sw[u.val + 1]'(by omega) = b_cur[0]'(s5_lt0_len hblen hM3) := by
      dsimp only [b_sw]; rw [List.getElem_set_self]
    have hbsw_o : ∀ i (hi : i < 3), i ≠ 0 → i ≠ u.val + 1 → b_sw[i]'(by omega) = b_cur[i]'(by omega) := by
      intro i hi h0 hk; dsimp only [b_sw]; rw [List.getElem_set_ne (Ne.symm hk), List.getElem_set_ne (Ne.symm h0)]
    have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) := by
      have h1 : b_sw = b_cur.swap 0 (u.val + 1) := by
        apply List.ext_getElem (by simp [hbsw_len, hblen]); intro i hi1 hi2
        by_cases h0 : i = 0; · subst h0; rw [hbsw_0, List.getElem_swap_left, dif_pos (by omega)]
        · by_cases hk : i = u.val + 1; · subst hk; rw [hbsw_k, List.getElem_swap_right, dif_pos (by omega)]
          · rw [hbsw_o i (by omega) h0 hk, List.getElem_swap_of_ne h0 hk]
      rw [h1]; exact Multiset.coe_eq_coe.mpr (List.swap_perm b_cur 0 (u.val + 1))
    have hbsw2 : ∀ it ∈ b_sw, 2 ≤ it.deg := fun it hit => hb2 it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))
    have hbsw_sum : (b_sw.map S5Item.deg).sum = (b_cur.map S5Item.deg).sum := by
      simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hbsw_ms
    rcases s5_diag_M3_hub_swap b_sw c_in hbsw_len hclen hbsw2 (by rw [hbsw_0]; exact hbu3) hc2 hc0
        (by omega) (by omega) hsrb hsrc (Or.inl ⟨hc10, hc20⟩) with
      ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
    exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
      hbsw_len, hbsw_ms, hbsw_0, hbsw_k, hbsw_o, hdt, hb0e, hc0e, hpt, hebt, hect, hne,
      Or.inr (Or.inl rfl), fun h => hxor (by omega) u.val u.isLt, fun _ => hxor⟩
  · have hall : sr ≤ s5DcapAll b_cur c_in := by rcases hsr.1 with h | h; exact h; omega
    rcases s5_hub_swap_diag b_cur c_in hM3 hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hall (u.val + 1) (by omega) (by omega) hbu3 hbu_le_0 with
      ⟨d00_a, de_a, di_a, ebi_a, eci_a, eb0_a, ec0_a, hdila, hebla, hecla,
       h1a, h2a, h3a, h4a, h5a, h6a, h7a, h8a, h9a, h10a, h11a, _⟩
    let δ1 := min d00_a (min (ebi_a[u.val]'(by omega)) (eci_a[u.val]'(by omega)))
    let δ2 := min de_a (eci_a[u.val]'(by omega) - δ1)
    let d00_b := d00_a - δ1; let de_b := de_a - δ2
    let eb0_b := eb0_a + δ1; let ec0_b := ec0_a + δ1 + δ2
    let di_b := di_a.set u.val (di_a[u.val]'(by omega) + δ1 + δ2)
    let ebi_b := ebi_a.set u.val (ebi_a[u.val]'(by omega) - δ1)
    let eci_b := eci_a.set u.val (eci_a[u.val]'(by omega) - δ1 - δ2)
    have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (v : ℕ),
        (L.set idx v).sum + L[idx]'hidx = L.sum + v := by
      intro L; induction L with
      | nil => intro _ h; simp at h
      | cons a r ih =>
        intro idx hidx v; cases idx with
        | zero => simp; omega
        | succ k => have h := ih k (by simp at hidx; omega) v; simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; omega
    have hdi_s := hsum_set di_a u.val (by omega) (di_a[u.val]'(by omega) + δ1 + δ2)
    have hebi_s := hsum_set ebi_a u.val (by omega) (ebi_a[u.val]'(by omega) - δ1)
    have heci_s := hsum_set eci_a u.val (by omega) (eci_a[u.val]'(by omega) - δ1 - δ2)
    have hpt_b : ∀ i (hi : i < M - 1),
        2 + di_b[i]'(by simp [di_b, hdila]; omega) + (if i = u.val then de_b else 0) +
          ebi_b[i]'(by simp [ebi_b, hebla]; omega) = (b_sw[i + 1]'(by simp [b_sw, hblen]; omega)).deg ∧
        2 + di_b[i]'(by simp [di_b, hdila]; omega) + eci_b[i]'(by simp [eci_b, hecla]; omega) =
          (c_in[i + 1]'(by omega)).deg := fun i hi => by
      have hpti := h9a i hi
      by_cases hiu : i = u.val
      · subst hiu
        simp only [di_b, ebi_b, eci_b, List.getElem_set_self, Nat.add_sub_cancel, eq_self, ↓reduceIte] at hpti ⊢
        have hδ1_b : δ1 ≤ ebi_a[u.val]'(by omega) := le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
        have hδ1_c : δ1 ≤ eci_a[u.val]'(by omega) := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
        have hδ2_de : δ2 ≤ de_a := Nat.min_le_left _ _
        have hδ2_c : δ2 ≤ eci_a[u.val]'(by omega) - δ1 := Nat.min_le_right _ _
        dsimp only [de_b] at *
        rw [h4a]
        have harith : ∀ x y z a b c d1 d2 : ℕ,
            2 + x + a + b = y → 2 + x + c = z → d1 ≤ b → d1 ≤ c → d2 ≤ a → d2 ≤ c - d1 →
            2 + (x + d1 + d2) + (a - d2) + (b - d1) = y ∧ 2 + (x + d1 + d2) + (c - d1 - d2) = z := by clear * - ; omega
        exact harith _ _ _ _ _ _ δ1 δ2 hpti.1 hpti.2 hδ1_b hδ1_c hδ2_de hδ2_c
      · simp only [di_b, ebi_b, eci_b, List.getElem_set_ne (Ne.symm hiu), hiu, ↓reduceIte,
          show (i = u.val + 1 - 1) = False from by simp; omega] at hpti ⊢
        exact hpti
    have hδ1_d : δ1 ≤ d00_a := Nat.min_le_left _ _
    have hδ1_b : δ1 ≤ ebi_a[u.val]'(by omega) := le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
    have hδ1_c : δ1 ≤ eci_a[u.val]'(by omega) := le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    have hδ2_de : δ2 ≤ de_a := Nat.min_le_left _ _
    have hδ2_c : δ2 ≤ eci_a[u.val]'(by omega) - δ1 := Nat.min_le_right _ _
    have hxor_u_b : 0 < d00_b + de_b → ebi_b[u.val]'(by simp [ebi_b, hebla]) = 0 ∨
        eci_b[u.val]'(by simp [eci_b, hecla]) = 0 := fun hp => by
      simp only [ebi_b, eci_b, List.getElem_set_self]
      by_cases h1 : 0 < d00_b
      · dsimp only [d00_b, δ1] at h1 ⊢; clear * - h1; omega
      · have h2 : 0 < de_b := by omega
        dsimp only [de_b, δ2] at h2 ⊢; clear * - h2; omega
    by_cases hok_b : d00_b = 0 ∨ 1 ≤ eb0_b + ec0_b
    · exact ⟨d00_b, 0, de_b, u, u, di_b, ebi_b, eci_b, eb0_b, ec0_b,
        by simp [di_b, hdila], by simp [ebi_b, hebla], by simp [eci_b, hecla],
        h1a, h2a, h3a, h4a, h5a,
        (by clear * - ; intro a b c d e f g h1 h2 h3 h4; omega : ∀ a b c d e f g : ℕ,
          a + b + c = sr → d + e = c + (e + f + g) → f ≤ a → g ≤ b →
          a - f + 0 + (b - g) + d = sr) d00_a de_a di_a.sum di_b.sum (di_a[u.val]'(by omega)) δ1 δ2
          (by clear * - h6a; omega) hdi_s hδ1_d hδ2_de,
        (by clear * - ; intro a b f x h1 h2; omega : ∀ a b f x : ℕ,
          3 + a + b = x → f ≤ a → 3 + (a - f) + 0 + (b + f) = x) d00_a eb0_a δ1 _ h7a hδ1_d,
        (by clear * - ; intro a b c f g x h1 h2 h3; omega : ∀ a b c f g x : ℕ,
          3 + a + b + c = x → f ≤ a → g ≤ b → 3 + (a - f) + (b - g) + (c + f + g) = x) d00_a de_a ec0_a δ1 δ2 _ h8a hδ1_d hδ2_de,
        fun i hi => by simpa using hpt_b i hi,
        (by clear * - ; intro a b c e f h1 h2 h3; omega : ∀ a b c e f : ℕ,
          a + b = c₁ → c + e = b + (e - f) → f ≤ e → a + f + c = c₁) eb0_a ebi_a.sum ebi_b.sum (ebi_a[u.val]'(by omega)) δ1 h10a hebi_s hδ1_b,
        (by clear * - ; intro a b c e f g h1 h2 h3 h4; omega : ∀ a b c e f g : ℕ,
          a + b = b₁ → c + e = b + (e - f - g) → f ≤ e → g ≤ e - f → a + f + g + c = b₁) ec0_a eci_a.sum eci_b.sum (eci_a[u.val]'(by omega)) δ1 δ2 h11a heci_s hδ1_c hδ2_c,
        fun h => by omega, hok_b.imp id Or.inr, hxor_u_b, fun h => (hM3_eq h).elim⟩
    · have hd00b_p : 0 < d00_b := by omega
      have hec0b_z : ec0_b = 0 := by omega
      have hec_sum_pos : 0 < eci_b.sum :=
        (by clear * - ; intro a b c e f g h1 h2 h3 h4 h5 h6; omega : ∀ a b c e f g : ℕ,
          a + b = b₁ → c + e = b + (e - f - g) → a + f + g = 0 → 1 ≤ b₁ → f ≤ e → g ≤ e - f → 0 < c)
          ec0_a eci_a.sum eci_b.sum (eci_a[u.val]'(by omega)) δ1 δ2 h11a heci_s hec0b_z hb1 hδ1_c hδ2_c
      have hex_jc : ∃ jc : Fin (M - 1), 1 ≤ eci_b[jc.val]'(by simp [eci_b, hecla]) := by
        by_contra hall0; push Not at hall0
        have hz : eci_b.sum = 0 := List.sum_eq_zero (fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          have := hall0 ⟨i, by simp [eci_b, hecla] at hi; omega⟩; dsimp only at this; clear * - this; omega)
        omega
      rcases hex_jc with ⟨jc, hjc_pos⟩
      have hjc_ne : 0 < de_b → jc ≠ u := by
        intro hdep heq; subst heq
        have hz : eci_b[jc.val]'(by simp [eci_b, hecla]) = 0 := by
          simp only [eci_b, List.getElem_set_self]; clear * - hdep; dsimp only [de_b, δ2] at hdep ⊢; omega
        omega
      let eci_c := eci_b.set jc.val (eci_b[jc.val]'(by simp [eci_b, hecla]) - 1)
      have heci_cs := hsum_set eci_b jc.val (by simp [eci_b, hecla])
        (eci_b[jc.val]'(by simp [eci_b, hecla]) - 1)
      refine ⟨d00_b - 1, 1, de_b, jc, u, di_b, ebi_b, eci_c, eb0_b, ec0_b + 1,
        by simp [di_b, hdila], by simp [ebi_b, hebla], by simp [eci_c, eci_b, hecla],
        h1a, h2a, h3a, h4a, h5a,
        (by clear * - ; intro a b c d e f g h1 h2 h3 h4 h5; omega : ∀ a b c d e f g : ℕ,
          a + b + c = sr → d + e = c + (e + f + g) → 0 < a - f → f ≤ a → g ≤ b →
          a - f - 1 + 1 + (b - g) + d = sr) d00_a de_a di_a.sum di_b.sum (di_a[u.val]'(by omega)) δ1 δ2
          (by clear * - h6a; omega) hdi_s hd00b_p hδ1_d hδ2_de,
        (by clear * - ; intro a b f x h1 h2 h3; omega : ∀ a b f x : ℕ,
          3 + a + b = x → 0 < a - f → f ≤ a → 3 + (a - f - 1) + 1 + (b + f) = x) d00_a eb0_a δ1 _ h7a hd00b_p hδ1_d,
        (by clear * - ; intro a b c f g x h1 h2 h3 h4; omega : ∀ a b c f g x : ℕ,
          3 + a + b + c = x → 0 < a - f → f ≤ a → g ≤ b → 3 + (a - f - 1) + (b - g) + (c + f + g + 1) = x) d00_a de_a ec0_a δ1 δ2 _ h8a hd00b_p hδ1_d hδ2_de,
        fun i hi => ?_,
        (by clear * - ; intro a b c e f h1 h2 h3; omega : ∀ a b c e f : ℕ,
          a + b = c₁ → c + e = b + (e - f) → f ≤ e → a + f + c = c₁) eb0_a ebi_a.sum ebi_b.sum (ebi_a[u.val]'(by omega)) δ1 h10a hebi_s hδ1_b,
        (by clear * - ; intro a b c d e x f g h1 h2 h3 h4 h5 h6; omega : ∀ a b c d e x f g : ℕ,
          a + b = b₁ → c + e = b + (e - f - g) → d + x = c + (x - 1) → 1 ≤ x → f ≤ e → g ≤ e - f →
          a + f + g + 1 + d = b₁) ec0_a eci_a.sum eci_b.sum eci_c.sum (eci_a[u.val]'(by omega)) (eci_b[jc.val]'(by simp [eci_b, hecla])) δ1 δ2
          h11a heci_s heci_cs hjc_pos hδ1_c hδ2_c,
        fun _ hde => hjc_ne hde, Or.inr (Or.inr (by omega)), ?_, fun h => (hM3_eq h).elim⟩
      · have h := hpt_b i hi
        refine ⟨h.1, ?_⟩
        by_cases hij : i = jc.val
        · subst hij; simp only [eci_c, List.getElem_set_self, ↓reduceIte]; clear * - h hjc_pos; omega
        · simp only [eci_c, List.getElem_set_ne (Ne.symm hij), hij, ↓reduceIte]; exact h.2
      · intro _
        rcases hxor_u_b (by omega) with h1 | h2
        · exact Or.inl h1
        · right; by_cases hju : u.val = jc.val
          · have hju_f : u = jc := Fin.ext hju; subst hju_f
            simp only [eci_c, List.getElem_set_self]; clear * - h2; omega
          · simp only [eci_c, List.getElem_set_ne (Ne.symm hju)]; exact h2


private lemma s5_hub_swap_c_resat_W0 {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hc1 : 1 ≤ c₁) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (b_cur[1]'(by omega)).deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
        (b_cur[2]'(by omega)).deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg))
    (u : Fin (M - 1)) (hcu3 : 3 ≤ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg)
    (hcu_le_0 : (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg) :
    let c_sw := (c_in.set 0 (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt))).set (u.val + 1) (c_in[0]'(s5_lt0_len hclen hM3))
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      c_sw.length = M ∧ (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) ∧
      c_sw[0]'(by simp [c_sw, hclen]; omega) = c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt) ∧
      c_sw[u.val + 1]'(by simp [c_sw, hclen]; omega) = c_in[0]'(s5_lt0_len hclen hM3) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 → c_sw[i]'(by simp [c_sw, hclen]; omega) = c_in[i]'(by omega)) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_sw[0]'(by simp [c_sw, hclen]; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_sw[i + 1]'(by simp [c_sw, hclen]; omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (d_00 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0) ∧
      (0 < d_00 + d_start → eb_int[u.val]'(hebl.symm ▸ u.isLt) = 0 ∨ ec_int[u.val]'(hecl.symm ▸ u.isLt) = 0) ∧
      (M = 3 → 0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(by omega) = 0 ∨ ec_int[i]'(by omega) = 0) := by
  have hsr_sym : (sr ≤ s5DcapAll c_in b_cur ∨ M = 3) ∧
      (M = 3 → sr ≤ c₁ ∧ sr ≤ b₁ ∧
        (b_cur[1]'(s5_lt1_len hblen hM3)).deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg ∧
        (b_cur[2]'(by omega)).deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg) := by
    refine ⟨?_, fun h3 => by rcases hsr.2 h3 with ⟨a, b, c, d⟩; exact ⟨b, a, c, d⟩⟩
    rcases hsr.1 with hall | h3
    · left
      have h1 := s5DcapAll_add_one_eq b_cur c_in (by omega) hblen hclen hb0 hc0
      have h2 := s5DcapAll_add_one_eq c_in b_cur (by omega) hclen hblen hc0 hb0
      have hzip_sym : ∀ (U V : List ℕ), U.length = V.length →
          ((U.zip V).map (fun p => min p.1 p.2)).sum = ((V.zip U).map (fun p => min p.1 p.2)).sum := by
        intro U; induction U with
        | nil => intro V h; cases V with | nil => simp | cons _ _ => simp at h
        | cons a r ih => intro V h; cases V with | nil => simp at h | cons b s =>
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih s (by simpa using h)]; omega
      have hz := hzip_sym (b_cur.map (fun it => it.deg - 2)) (c_in.map (fun it => it.deg - 2)) (by simp [hblen, hclen])
      omega
    · exact Or.inr h3
  rcases s5_hub_swap_b_resat_W0 (b₁ := c₁) (c₁ := b₁) c_in b_cur hM3 hc1 hclen hblen hc2 hc0 hb2 hb0
      (by omega) (by omega) hsr_sym u hcu3 hcu_le_0 with
    ⟨d00, de, ds, je, js, di, eci, ebi, ec0, eb0, hdil, hecl, hebl,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
    h1, h2, h3, h4, h5, by omega, h8, h7, fun i hi => ⟨(h9 i hi).2, (h9 i hi).1⟩,
    h11, h10, fun a b => (h12 b a).symm,
    by rcases h13 with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (by omega)),
    fun h => (h14 h).symm, fun h3 hp i hi => (h15 h3 (by omega) i hi).symm⟩


private lemma s5_dm2_swap_v_ne {M p q t b₁ c₁ D_tot Du Wu Dv Wv : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hsum_f : p + q + t = (2 * M + 1) + D_tot + b₁ + c₁)
    (hDu_fail : (1 + Du + Wu > (t - M) + q - 1 ∧ 2 * Wu ≤ b₁ + c₁ + 2) ∨ 2 * Du > D_tot + (b₁ + c₁))
    (hDv : Dv + Du ≤ D_tot) (hWv : Wv ≤ b₁ + c₁)
    (hM3_Wv : M = 3 → Wv ≤ b₁ + c₁ - 1 ∨ (b₁ = 1 ∧ c₁ = 1)) :
    1 + Dv + Wv ≤ (t - M) + q - 1 := by
  have _ := hp2
  have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by omega
  rcases hDu_fail with ⟨hgt, hWu⟩ | hbig
  · by_cases hM4 : 4 ≤ M
    · clear * - hM4 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hgt hWu hDv hWv; omega
    · have hM3_eq : M = 3 := by omega
      rcases hM3_Wv hM3_eq with hlt | ⟨hb1_1, hc1_1⟩
      · clear * - hM3_eq hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hgt hWu hDv hlt; omega
      · clear * - hM3_eq hp2 hpq hq3 hqt hMt1 hb1_1 hc1_1 hsum_f h3pq hgt hWu hDv hWv; omega
  · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f hbig hDv hWv; omega


private lemma s5_dm2_swap_u_or {M p q t b₁ c₁ Db Dc D_tot B0 Bu C0_d Cu Wu Wb Wc : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (hsum_f : p + q + t = (2 * M + 1) + D_tot + b₁ + c₁) (hD_eq : Db + Dc = D_tot)
    (hB_le : B0 + Bu ≤ Db) (hC_le : C0_d + Cu ≤ Dc)
    (hDu_fail : (1 + (Bu + Cu) + Wu > (t - M) + q - 1 ∧ 2 * Wu ≤ b₁ + c₁ + 2) ∨
      2 * (Bu + Cu) > D_tot + (b₁ + c₁))
    (hWb : 2 * Wb ≤ max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2))
    (hWc : 2 * Wc ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2))
    (hM3_tight : M = 3 → 2 * Wu = b₁ + c₁ + 2 → 2 * Wb ≤ b₁ + c₁ + 2 ∧ 2 * Wc ≤ b₁ + c₁ + 2) :
    1 + (B0 + Cu) + Wb ≤ (t - M) + q - 1 ∨ 1 + (Bu + C0_d) + Wc ≤ (t - M) + q - 1 := by
  have _ := hp2
  have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by omega
  rcases le_max_iff.mp hWb with hWb1 | hWb2 <;> rcases le_max_iff.mp hWc with hWc1 | hWc2
  · rcases hDu_fail with ⟨hgt, hWu⟩ | hbig
    · by_cases hM3_eq : M = 3
      · by_cases htight : 2 * Wu = b₁ + c₁ + 2
        · rcases hM3_tight hM3_eq htight with ⟨hWb', hWc'⟩
          clear * - hM3_eq hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt htight hWb' hWc'; omega
        · clear * - hM3_eq hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt hWu htight hWb1 hWc1; omega
      · clear * - hM3 hM3_eq hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt hWu hWb1 hWc1; omega
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hbig hWb1 hWc1; omega
  · rcases hDu_fail with ⟨hgt, hWu⟩ | hbig
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt hWu hWb1 hWc2; omega
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hbig hWb1 hWc2; omega
  · rcases hDu_fail with ⟨hgt, hWu⟩ | hbig
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt hWu hWb2 hWc1; omega
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hbig hWb2 hWc1; omega
  · rcases hDu_fail with ⟨hgt, hWu⟩ | hbig
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hgt hWu hWb2 hWc2; omega
    · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f h3pq hD_eq hB_le hC_le hbig hWb2 hWc2; omega


private lemma s5e1_dF_head_add_le {M : ℕ} (hM3 : 3 ≤ M) (L : List S5Item) (hL : L.length = M) (i : Fin (M - 1)) :
    (L[0]'(s5_lt0_len hL hM3)).dF + (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF ≤ s5ItemsDF L := by
  have hsp := s5e1_itemsDF_split L hL (by clear * - hM3; omega)
  have hm := List.le_sum_of_mem (List.mem_map_of_mem (f := fun u : Fin (M - 1) => (L[u.val + 1]'(s5_lt_succ_len hL u.isLt)).dF) (List.mem_finRange i))
  omega


private lemma s5e1_dF_pair_le {M : ℕ} (hM3 : 3 ≤ M) (L : List S5Item) (hL : L.length = M) (i j : Fin (M - 1)) (hij : i ≠ j) :
    (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF + (L[j.val + 1]'(s5_lt_succ_len hL j.isLt)).dF ≤ s5ItemsDF L := by
  have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - hL; omega)).dF := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro k hk _; simp
  dsimp only [s5ItemsDF]; rw [h1]
  have hne : (⟨i.val + 1, by clear * - hM3; omega⟩ : Fin M) ≠ ⟨j.val + 1, by clear * - hM3; omega⟩ :=
    fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
  have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - hL; omega)).dF)
    (Finset.subset_univ ({⟨i.val + 1, by clear * - hM3; omega⟩, ⟨j.val + 1, by clear * - hM3; omega⟩} : Finset (Fin M)))
  rw [Finset.sum_pair hne] at hle; exact hle


private lemma s5_lt0 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 0 < n := by omega


private lemma s5_succ_lt {M n i : ℕ} (h1 : n = M) (hi : i < M - 1) : i + 1 < n := by omega


private def s5ItemU1 (it : S5Item) : ℕ :=
  (it.ops.filter (fun op => decide (s5OpDF op = 1))).length


private lemma s5g_lt0_ge4 {M n : ℕ} (h1 : n = M) (h2 : 4 ≤ M) : 0 < n := by omega

private lemma s5g_lt1 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 1 < n := by omega

private lemma s5g_lt2_ge3 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 2 < n := by omega

private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it


private lemma s5_F3A_dm2_wu_deg2 {M sr b₁ c₁ d00 ds de eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (_hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf)
    (hsrc : sr + 3 ≤ M + c₁)
    (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hdt : d00 + ds + de + di.sum = sr)
    (hb0e : 3 + d00 + ds + eb0 = (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hc0e : 3 + d00 + de + ec0 = (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) =
        (bf[i + 1]'(s5_succ_lt hbfl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) =
        (cf[i + 1]'(s5_succ_lt hcfl hi)).deg)
    (hebt : eb0 + ebi.sum = c₁) (hect : ec0 + eci.sum = b₁)
    (hne : 0 < ds → 0 < de → js ≠ je)
    (hdom_d00 : 0 < d00 → ∀ i (hi : i < M - 1),
      ebi[i]'(hebl.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0)
    (hW_le2 : ∀ i (hi : i < M - 1),
      ebi[i]'(hebl.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0 + 2)
    (u : Fin (M - 1)) (hbu2 : (bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).deg = 2) :
    (M = 3 → 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁) ∧
    (M = 4 → 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 1) ∧
    ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ b₁ := by
  have hb_dom : ∀ i (hi : i < M), (bf[i]'(hbfl.symm ▸ hi)).deg ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg := fun i hi => by
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (hbfl.symm ▸ hi)
  have hc_dom : ∀ i (hi : i < M), (cf[i]'(hcfl.symm ▸ hi)).deg ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg := fun i hi => by
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (hcfl.symm ▸ hi)
  have hptu := hpt u.val u.isLt
  have hebi_u0 : ebi[u.val]'(hebl.symm ▸ u.isLt) = 0 := by clear * - hptu hbu2; omega
  have h1 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (hecl.symm ▸ u.isLt))
  have hc_le := hc_dom (u.val + 1) (by clear * - u; omega)
  have hde_pos : d00 = 0 → 0 < de →
      je ≠ u ∧ je.val < u.val ∧
      (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).deg ≤ (cf[je.val + 1]'(s5_succ_lt hcfl je.isLt)).deg ∧
      (if je.val = js.val then ds else 0) = 0 ∧
      eci[je.val]'(hecl.symm ▸ je.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ eci.sum := by
    intro _ hde
    have hje_ne_u : je ≠ u := fun h => by subst h; simp only [↓reduceIte] at hptu; clear * - hptu hbu2 hde; omega
    have hptje := hpt je.val je.isLt; simp only [↓reduceIte] at hptje
    have hje_lt_u : je.val < u.val := by
      by_contra hle
      have hge := list_pairwise_ge_getElem hbpw (i := u.val + 1) (j := je.val + 1)
        (by have : u.val ≠ je.val := fun h => hje_ne_u (Fin.ext h.symm); clear * - hle this; omega)
        (s5_succ_lt hbfl je.isLt)
      clear * - hge hptje hbu2 hde; omega
    have hc_u_le_je := list_pairwise_ge_getElem hcpw (i := je.val + 1) (j := u.val + 1)
      (by clear * - hje_lt_u; omega) (s5_succ_lt hcfl u.isLt)
    have hje_ds0 : (if je.val = js.val then ds else 0) = 0 := by
      by_cases hds0 : ds = 0
      · simp [hds0]
      · have hne' := hne (by clear * - hds0; omega) hde
        rw [if_neg (fun h => hne' (Fin.ext h.symm))]
    have heci_pair : eci[je.val]'(hecl.symm ▸ je.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ eci.sum := by
      have hof : eci = List.ofFn (fun k : Fin (M - 1) => eci[k.val]'(hecl.symm ▸ k.isLt)) := by
        apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
      rw [congrArg List.sum hof, List.sum_ofFn]
      have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => eci[k.val]'(hecl.symm ▸ k.isLt))
        (Finset.subset_univ ({je, u} : Finset (Fin (M - 1))))
      rw [Finset.sum_pair hje_ne_u] at hle; exact hle
    exact ⟨hje_ne_u, hje_lt_u, hc_u_le_je, hje_ds0, heci_pair⟩
  refine ⟨fun hM3_eq => ?_, fun hM4_eq => ?_, by clear * - hebi_u0 h1 hect; omega⟩
  · by_cases hd00_p : 0 < d00
    · have h2 := hdom_d00 hd00_p u.val u.isLt; clear * - h1 h2 hebi_u0 hebt hect; omega
    · have hd00 : d00 = 0 := by clear * - hd00_p; omega
      by_cases hde_p : 0 < de
      · rcases hde_pos hd00 hde_p with ⟨hje_ne_u, _, hc_u_le_je, hje_ds0, heci_pair⟩
        have hptje := hpt je.val je.isLt; simp only [↓reduceIte] at hptje; rw [hje_ds0] at hptje
        have hb_je_le := hb_dom (je.val + 1) (by clear * - je; omega)
        have hu_ds : (if u.val = js.val then ds else 0) = ds := by
          by_cases hds0 : ds = 0
          · simp [hds0]
          · have hne' := hne (by clear * - hds0; omega) hde_p
            rw [if_pos (by have h1u := u.isLt; have h2j := je.isLt; have h3s := js.isLt; have h4 : js.val ≠ je.val := fun h => hne' (Fin.ext h); have h5 : je.val ≠ u.val := fun h => hje_ne_u (Fin.ext h); clear * - hM3_eq h1u h2j h3s h4 h5; omega)]
        rw [hu_ds] at hptu
        clear * - hd00 hde_p hbu2 hebi_u0 hptu hptje hb0e hc0e hb_je_le hc_le hc_u_le_je heci_pair hebt hect hc1; omega
      · have hde0 : de = 0 := by clear * - hde_p; omega
        simp only [hd00, hde0, ite_self, add_zero] at hptu hc0e
        clear * - h1 hebi_u0 hect hptu hc0e hc_le hc1; omega
  · by_cases hd00_p : 0 < d00
    · have h2 := hdom_d00 hd00_p u.val u.isLt; clear * - h1 h2 hebi_u0 hebt hect; omega
    · have hd00 : d00 = 0 := by clear * - hd00_p; omega
      by_cases hde_p : 0 < de
      · rcases hde_pos hd00 hde_p with ⟨_, _, hc_u_le_je, hje_ds0, heci_pair⟩
        have hptje := hpt je.val je.isLt; simp only [↓reduceIte] at hptje; rw [hje_ds0] at hptje
        have hW2 := hW_le2 u.val u.isLt
        have hdi_je := List.le_sum_of_mem (List.getElem_mem (l := di) (n := je.val) (hdil.symm ▸ je.isLt))
        clear * - hd00 hde_p hbu2 hebi_u0 hptu hptje hc0e hc_le hc_u_le_je heci_pair hdi_je hW2 hdt hebt hect hsrc hM4_eq hc1; omega
      · have hde0 : de = 0 := by clear * - hde_p; omega
        simp only [hd00, hde0, ite_self, add_zero] at hptu hc0e
        clear * - h1 hebi_u0 hect hptu hc0e hc_le hc1; omega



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


private def S5Dm2Cert (_d p q t sr b₁ c₁ : ℕ) (bm cm : Multiset S5Item) : Prop :=
  ∀ (n : ℕ) (bf cf : List S5Item),
    (hbf : bf.length = n + 3) → (hcf : cf.length = n + 3) →
    (bf : Multiset S5Item) = bm → (cf : Multiset S5Item) = cm →
    (n + 4 ≤ t ∧ n + 3 ≤ p + q - 2) →
    (∀ it ∈ bf, ∀ op ∈ it.ops, ∀ y k, op ≠ S5Op.partC y k) →
    ∃ (π : Bool → Perm (Fin (n + 3))) (d0 : ℕ) (e0 k0 : Bool → ℕ) (m : Fin 3 → ℕ)
      (j : Bool → Fin (n + 2)) (di : Fin (n + 2) → ℕ) (ek : Bool → Fin (n + 2) → ℕ)
      (P : Fin (n + 2) → Fin 3) (tg : Bool → Fin (n + 3) → List (Fin 3)),
      let U k := univ.filter (P · = k)
      let o (s : Bool) (i : Fin (n + 3)) :=
        (if s then bf[(π true i).val]'(by omega) else cf[(π false i).val]'(by omega)).ops.map s5OpDF
      let d (s : Bool) (i : Fin (n + 3)) :=
        (if s then bf[(π true i).val]'(by omega) else cf[(π false i).val]'(by omega)).deg
      let F k := (U k).card + (U (k + 2)).card + 1 +
        (∑ s : Bool, ∑ i : Fin (n + 3), (((o s i).zip (tg s i)).map (fun z => if z.2 = k then z.1 else 0)).sum) + m k
      (∀ s i, (tg s i).length = (o s i).length) ∧ ((U 0).card = 0 ∨ (U 1).card = 0 ∨ (U 2).card = 0 ∨ d0 = 0) ∧
      (0 < e0 true → 0 < e0 false → j true ≠ j false) ∧ d0 + e0 true + e0 false + (∑ u, di u) = sr ∧
      k0 true + (∑ u, ek true u) = c₁ ∧ k0 false + (∑ u, ek false u) = b₁ ∧ (∀ s, 3 + d0 + e0 s + k0 s = d s 0) ∧
      (∀ s u, 2 + di u + (if u = j !s then e0 !s else 0) + ek s u = d s u.succ) ∧
      (∀ s u, ∀ f ∈ tg s u.succ, f ≠ P u + 2) ∧ (∑ k, m k) = b₁ + c₁ ∧ F 0 = t ∧ F 1 = p ∧ F 2 = q ∧
      ∀ k, (∑ u ∈ U k, (ek true u + ek false u)) ≤ m k + m (k + 1)

private lemma s5_originA_hi_regime_close {d M p q t sr b₁ c₁ : ℕ}
    (_hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (_hpq : p ≤ q) (_hq3 : 3 ≤ q) (_hqt : q ≤ t)
    (hhi : ¬ (M + 1 ≤ t ∧ M ≤ p + q - 2)) (_hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (_hcfl : cf.length = M)
    (_hbflex : List.Pairwise s5LexItems bf) (_hcflex : List.Pairwise s5LexItems cf)
    (_hbf_all : ∀ it ∈ bf, it.valid true) (_hbf0 : 3 ≤ (bf[0]'(by clear * - hbfl _hM3; omega)).deg)
    (_hcf_all : ∀ it ∈ cf, it.valid false) (_hcf0 : 3 ≤ (cf[0]'(by clear * - _hcfl _hM3; omega)).deg)
    (_hnot33_D0 : s5ItemsDF bf + s5ItemsDF cf = 0 →
      ¬ ((bf[0]'(by clear * - hbfl _hM3; omega)).deg = 3 ∧ (cf[0]'(by clear * - _hcfl _hM3; omega)).deg = 3))
    (_hsum1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (_hsum2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (_hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (_hsrc : sr + 3 ≤ M + c₁) (_hsrb : sr + 3 ≤ M + b₁)
    (_hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (_hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  intro n bf' _ hbf' _ hbm _ hlow _
  have hM : M = n + 3 := by
    have h1 := congrArg Multiset.card hbm
    simp only [Multiset.coe_card, hbf', hbfl] at h1; exact h1.symm
  subst hM; exact (hhi hlow).elim

private lemma s5_originA1_apply_theta {d M p q t sr b₁ c₁ l₁ l₂ l₃ m0 m1 m2
    d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hl1 : 1 ≤ l₁) (hl2 : 1 ≤ l₂) (hl3 : 1 ≤ l₃)
    (hM_eq : M = l₁ + l₂ + l₃ - 2) (hd00_ok : l₁ = 1 ∨ l₂ = 1 ∨ l₃ = 1 ∨ d_00 = 0)
    (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (_hb_all : ∀ it ∈ b_cur, it.valid true) (_hc_all : ∀ it ∈ c_in, it.valid false)
    (wOps0 cOps0 : List (S5Op × Fin 3))
    (hw0_map : wOps0.map Prod.fst = (b_cur[0]'(by clear * - hblen hM3; omega)).ops)
    (hc0_map : cOps0.map Prod.fst = (c_in[0]'(by clear * - hclen hM3; omega)).ops)
    (wOpsI cOpsI : Fin (M - 1) → List (S5Op × Fin 3))
    (hwI_map : ∀ u : Fin (M - 1), (wOpsI u).map Prod.fst = (b_cur[u.val + 1]'(by clear * - hblen u; omega)).ops)
    (hcI_map : ∀ u : Fin (M - 1), (cOpsI u).map Prod.fst = (c_in[u.val + 1]'(by clear * - hclen u; omega)).ops)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by clear * - hblen hM3; omega)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by clear * - hclen hM3; omega)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by clear * - hebl hi; omega) =
        (b_cur[i + 1]'(by clear * - hblen hi; omega)).deg ∧
      2 + d_int[i]'(by clear * - hdil hi; omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by clear * - hecl hi; omega) =
        (c_in[i + 1]'(by clear * - hclen hi; omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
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
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  intro n bf cf hbf hcf hbm hcm _ _
  have hMn : M = n + 3 := by
    have h1 := congrArg Multiset.card hbm; simp only [Multiset.coe_card, hbf, hblen] at h1; exact h1.symm
  subst hMn
  change List (Fin (n + 2)) at P1_0 P2_0 P3_0
  change Fin (n + 2) at js je
  change Fin (n + 2) → List (S5Op × Fin 3) at wOpsI cOpsI
  have hpb : b_cur.Perm bf := Multiset.coe_eq_coe.mp hbm.symm
  have hpc : c_in.Perm cf := Multiset.coe_eq_coe.mp hcm.symm
  rcases list_perm_to_equiv hpb with ⟨σb, hσb⟩
  rcases list_perm_to_equiv hpc with ⟨σc, hσc⟩
  let eb : Fin (n + 3) ≃ Fin b_cur.length := finCongr hblen.symm
  let ec : Fin (n + 3) ≃ Fin c_in.length := finCongr hclen.symm
  let π : Bool → Perm (Fin (n + 3)) := fun s =>
    if s then eb.trans (σb.trans (finCongr hblen)) else ec.trans (σc.trans (finCongr hclen))
  have hπb : ∀ i : Fin (n + 3), bf[(π true i).val]'(by omega) = b_cur[i.val]'(by omega) := fun i => by
    have h := hσb (eb i); simpa [π, eb] using h.symm
  have hπc : ∀ i : Fin (n + 3), cf[(π false i).val]'(by omega) = c_in[i.val]'(by omega) := fun i => by
    have h := hσc (ec i); simpa [π, ec] using h.symm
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
  let e0 : Bool → ℕ := fun s => if s then d_start else d_end
  let k0 : Bool → ℕ := fun s => if s then eb0 else ec0
  let m : Fin 3 → ℕ := fun k => match k with | 0 => m0 | 1 => m1 | 2 => m2
  let j : Bool → Fin (n + 2) := fun s => if s then js else je
  let di : Fin (n + 2) → ℕ := fun u => d_int[u.val]'(by clear * - hdil u; omega)
  let ek : Bool → Fin (n + 2) → ℕ := fun s u =>
    if s then eb_int[u.val]'(by clear * - hebl u; omega) else ec_int[u.val]'(by clear * - hecl u; omega)
  let tg : Bool → Fin (n + 3) → List (Fin 3) := fun s i =>
    Fin.cases (if s then wOps0.map Prod.snd else cOps0.map Prod.snd)
      (fun u => if s then (wOpsI u).map Prod.snd else (cOpsI u).map Prod.snd) i
  have hzip_eq : ∀ (L : List (S5Op × Fin 3)) (k : Fin 3),
      (((L.map Prod.fst).map s5OpDF).zip (L.map Prod.snd) |>.map (fun z => if z.2 = k then z.1 else 0)).sum =
      (L.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := fun L k => by
    induction L with | nil => rfl | cons a tl ih => simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, ih]
  have hsum_d : (∑ u : Fin (n + 2), di u) = d_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil]); intro i hi _; simp only [List.getElem_ofFn, di]
  have hsum_eb : (∑ u : Fin (n + 2), ek true u) = eb_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp only [List.getElem_ofFn, ek, ite_true]
  have hsum_ec : (∑ u : Fin (n + 2), ek false u) = ec_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp only [List.getElem_ofFn, ek, Bool.false_eq_true, ite_false]
  have hsum_face : ∀ k : Fin 3,
      (∑ s : Bool, ∑ i : Fin (n + 3),
        ((((if s then bf[(π true i).val]'(by omega) else cf[(π false i).val]'(by omega)).ops.map s5OpDF).zip (tg s i)).map
          (fun z => if z.2 = k then z.1 else 0)).sum) =
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (n + 2), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (n + 2), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum) := fun k => by
    rw [Fintype.sum_bool, Fin.sum_univ_succ (n := n + 2), Fin.sum_univ_succ (n := n + 2)]
    have h0w : ((((bf[(π true 0).val]'(by omega)).ops.map s5OpDF).zip (tg true 0)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := by
      rw [hπb 0]; simp only [Fin.val_zero]; rw [← hw0_map]; exact hzip_eq wOps0 k
    have h0c : ((((cf[(π false 0).val]'(by omega)).ops.map s5OpDF).zip (tg false 0)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := by
      rw [hπc 0]; simp only [Fin.val_zero]; rw [← hc0_map]; exact hzip_eq cOps0 k
    have hIw : ∀ u : Fin (n + 2), ((((bf[(π true u.succ).val]'(by omega)).ops.map s5OpDF).zip (tg true u.succ)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := fun u => by
      rw [hπb u.succ]; simp only [Fin.val_succ]; rw [← hwI_map u]; exact hzip_eq (wOpsI u) k
    have hIc : ∀ u : Fin (n + 2), ((((cf[(π false u.succ).val]'(by omega)).ops.map s5OpDF).zip (tg false u.succ)).map (fun z => if z.2 = k then z.1 else 0)).sum =
        ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum := fun u => by
      rw [hπc u.succ]; simp only [Fin.val_succ]; rw [← hcI_map u]; exact hzip_eq (cOpsI u) k
    simp only [↓reduceIte, Bool.false_eq_true, h0w, h0c, hIw, hIc]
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
  refine ⟨π, d_00, e0, k0, m, j, di, ek, P, tg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s i; refine Fin.cases ?_ ?_ i
    · cases s <;> simp [tg, hπb, hπc, ← hw0_map, ← hc0_map]
    · intro u; cases s <;> simp [tg, hπb, hπc, ← hwI_map u, ← hcI_map u]
  · rcases hd00_ok with h1 | h2 | h3 | h4
    · exact Or.inl (by rw [← hU0c, hP1l]; omega)
    · exact Or.inr (Or.inl (by rw [← hU1c, hP2l]; omega))
    · exact Or.inr (Or.inr (Or.inl (by rw [← hU2c, hP3l]; omega)))
    · exact Or.inr (Or.inr (Or.inr h4))
  · exact hjs_ne
  · rw [hsum_d]; exact hd_tot
  · rw [hsum_eb]; exact heb_tot
  · rw [hsum_ec]; exact hec_tot
  · intro s; cases s
    · simpa [e0, k0, hπc] using hc0_eq
    · simpa [e0, k0, hπb] using hb0_eq
  · intro s u
    have hpu := hpt u.val u.isLt
    cases s
    · simpa [e0, di, ek, j, hπc, Fin.ext_iff] using hpu.2
    · simpa [e0, di, ek, j, hπb, Fin.ext_iff] using hpu.1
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
  · simp only [Fin.sum_univ_three, m]; exact hE_eq
  · dsimp only; simp only [zero_add]; rw [← hU0c, ← hU2c, hP1l, hP3l, hsum_face 0]; dsimp only [m]; clear * - hl1 hl3 hF0'; omega
  · dsimp only; simp only [Fin.reduceAdd]; rw [← hU1c, ← hU0c, hP2l, hP1l, hsum_face 1]; dsimp only [m]; clear * - hl1 hl2 hF1'; omega
  · dsimp only; simp only [Fin.reduceAdd]; rw [← hU2c, ← hU1c, hP3l, hP2l, hsum_face 2]; dsimp only [m]; clear * - hl2 hl3 hF2'; omega
  · intro k; fin_cases k
    · simpa [ek, m] using hU0s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW1
    · simpa [ek, m] using hU1s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW2
    · simpa [ek, m] using hU2s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW3


private lemma s5_originA1_D0_finish_gen {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt : M ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item)
    (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur)
    (hb_all : ∀ it ∈ b_cur, it.valid true ∧ it.ops = [])
    (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in)
    (hc_all : ∀ it ∈ c_in, it.valid false ∧ it.ops = [])
    (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hnot33 : ¬ ((b_cur[0]'(s5_lt0_len hblen hM3)).deg = 3 ∧ (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3))
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + b₁ + c₁)
    (hd : d = p + q + t + sr)
    (hsr : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in ∨
      sr ≤ s5DcapAll b_cur c_in ∨ (M = 3 ∧ sr ≤ b₁ ∧ sr ≤ c₁)) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  rcases s5_diag_originA1_dom b_cur c_in hM3 hblen hclen hbpw
      (fun it hit => (hb_all it hit).1.1) hb0 hcpw (fun it hit => (hc_all it hit).1.1) hc0
      hsum1 hsum2 hsr with
    ⟨d_00, d_start, d_end, js, je, d_int, eb_int, ec_int, eb0, ec0,
      hdil, hebl, hecl, hd_tot, hb0_eq, hc0_eq, hpt, heb_tot, hec_tot,
      hjs_ne, hfull_or, hdom_d00, hdom_all, _⟩
  let w : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  rcases s5_sort_desc ((List.finRange (M - 1)).map w) with ⟨L, hLperm, hLpw⟩
  have hLlen : L.length = M - 1 := by rw [hLperm.length_eq, List.length_map, List.length_finRange]
  have hw_sum : ((List.finRange (M - 1)).map w).sum = eb_int.sum + ec_int.sum := by
    have h1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
      congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
    have h2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
      congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    rw [hadd, h1, h2]
  have hLsum : (eb0 + ec0) + L.sum = b₁ + c₁ := by
    rw [hLperm.sum_eq, hw_sum]; clear * - heb_tot hec_tot; omega
  have hLdom : ∀ x ∈ L, x ≤ (eb0 + ec0) + 2 := fun x hx => by
    rcases List.mem_map.mp (hLperm.mem_iff.mp hx) with ⟨u, _, rfl⟩; exact hdom_all u.val u.isLt
  have hd00_dom : 0 < d_00 → ∀ x ∈ L, x ≤ eb0 + ec0 := fun hp x hx => by
    rcases List.mem_map.mp (hLperm.mem_iff.mp hx) with ⟨u, _, rfl⟩; exact hdom_d00 hp u.val u.isLt
  have hM3_ok : M = 3 → t = 3 → eb0 + ec0 = 0 → ∀ x ∈ L, x ≤ 1 := by
    intro hM3_eq ht3 hW0 x hx
    have hpos : 0 < d_00 + d_start + d_end := by
      by_cases h4 : 4 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg
      · clear * - hb0_eq hW0 h4; omega
      · have hc4 : 4 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg := by
          clear * - hb0 hc0 hnot33 h4; omega
        clear * - hc0_eq hW0 hc4; omega
    have hE2 : b₁ + c₁ = 2 := by clear * - hsum_f hM3_eq ht3 hp2 hpq hq3 hqt hb1 hc1; omega
    rcases List.mem_map.mp (hLperm.mem_iff.mp hx) with ⟨u, _, rfl⟩
    have heb_le : eb_int[u.val]'(hebl.symm ▸ u.isLt) ≤ eb_int.sum := List.le_sum_of_mem (List.getElem_mem _)
    have hec_le : ec_int[u.val]'(hecl.symm ▸ u.isLt) ≤ ec_int.sum := List.le_sum_of_mem (List.getElem_mem _)
    rcases hfull_or hpos u.val u.isLt with h0 | h0 <;>
      (dsimp only [w]; clear * - h0 heb_le hec_le heb_tot hec_tot hW0 hE2 hb1 hc1; omega)
  have hds_b : s5ItemsDS b_cur = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.ds, (hb_all it hit).2, s5OpsDS])
  have hds_c : s5ItemsDS c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; simp [S5Item.ds, (hc_all it hit).2, s5OpsDS])
  have hwms_b : s5ItemsWMs b_cur = (b_cur.map S5Item.deg : Multiset ℕ) := by
    dsimp only [s5ItemsWMs]; congr 1
    exact List.map_congr_left (fun it hit => by simp [S5Item.dbw, (hb_all it hit).2, s5OpsDBW])
  have hcms_c : s5ItemsCMs c_in = (c_in.map S5Item.deg : Multiset ℕ) := by
    dsimp only [s5ItemsCMs]; congr 1
    exact List.map_congr_left (fun it hit => by simp [S5Item.dbc, (hc_all it hit).2, s5OpsDBC])
  have hbext_b : s5ItemsBExt b_cur = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩
    simp [S5Item.bExt, (hb_all it hit).2, s5OpsBExt])
  have hbext_c : s5ItemsBExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩
    simp [S5Item.bExt, (hc_all it hit).2, s5OpsBExt])
  have hcext_b : s5ItemsCExt b_cur = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩
    simp [S5Item.cExt, (hb_all it hit).2, s5OpsCExt])
  have hcext_c : s5ItemsCExt c_in = 0 := List.sum_eq_zero (fun x hx => by
    rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩
    simp [S5Item.cExt, (hc_all it hit).2, s5OpsCExt])
  rcases s5_originA1_D0_partition hM3 hp2 hpq hq3 hqt hMt hMpq (by clear * - hb1 hc1; omega)
      (by clear * - hsum_f; omega) hLlen hLpw hLsum
      hLdom hd00_dom hM3_ok with
    ⟨l₁, l₃, L1, L3, hl1, hl1p, hl3, hl3q, hl13, hL1l, hL3l, hLms, hL1s, hL3s⟩ |
    ⟨hd00_z, l₁, l₃, x₂, L1, L3, hl1, hl1p, hl3, hl3q, hl13, hL1l, hL3l, hLms, hL1s, hx2s, hL3s⟩
  · have hsp : (L1 : Multiset ℕ) + (L3 : Multiset ℕ) = ((List.finRange (M - 1)).map w : Multiset ℕ) :=
      hLms.trans (Multiset.coe_eq_coe.mpr hLperm)
    rcases s5_pullback_finRange_split2 w L1 L3 hsp with ⟨P1, P3, hP1l, hP3l, hPms, _, _, hP1s, hP3s⟩
    exact s5_originA1_apply_theta (l₁ := l₁) (l₂ := 1) (l₃ := l₃)
      (m0 := t - M) (m1 := p - l₁) (m2 := q - l₃)
      hM3 (by omega) le_rfl (by omega) (by omega) (Or.inr (Or.inl rfl))
      b_cur c_in hblen hclen (fun it hit => (hb_all it hit).1) (fun it hit => (hc_all it hit).1)
      [] [] (by simp [(hb_all _ (List.getElem_mem _)).2]) (by simp [(hc_all _ (List.getElem_mem _)).2])
      (fun _ => []) (fun _ => [])
      (fun u => by simp [(hb_all _ (List.getElem_mem _)).2])
      (fun u => by simp [(hc_all _ (List.getElem_mem _)).2])
      js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
      P1 [] P3 (by omega) rfl (by omega) (by simpa using hPms)
      (fun _ _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩)
      (fun _ h => (List.not_mem_nil h).elim)
      (fun _ _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩)
      (by simp; clear * - hMt hM3 hl1 hl3 hl13; omega)
      (by simp; clear * - hl1 hl1p; omega)
      (by simp; clear * - hl3 hl3q; omega)
      (by clear * - hsum_f hMt hl1p hl3q hl13; omega)
      (by simpa [w, hP1s] using hL1s) (by simp)
      (by change (P3.map w).sum ≤ _; rw [hP3s]; clear * - hL3s; omega)
      (by rw [hds_b, hds_c]; clear * - hd; omega)
  · have hsp1 : (L1 : Multiset ℕ) + ((x₂ :: L3 : List ℕ) : Multiset ℕ) =
        ((List.finRange (M - 1)).map w : Multiset ℕ) := by
      have : (L1 : Multiset ℕ) + ((x₂ :: L3 : List ℕ) : Multiset ℕ) =
          (L1 : Multiset ℕ) + ({x₂} : Multiset ℕ) + (L3 : Multiset ℕ) := by
        simp [← Multiset.cons_coe, Multiset.singleton_add, add_assoc]
      rw [this]; exact hLms.trans (Multiset.coe_eq_coe.mpr hLperm)
    rcases s5_pullback_finRange_split2 w L1 (x₂ :: L3) hsp1 with
      ⟨P1, P23, hP1l, hP23l, hPms1, _, hP23m, hP1s, _⟩
    have hx2_mem : x₂ ∈ P23.map w := Multiset.mem_coe.mp (by rw [hP23m]; simp)
    rcases List.mem_map.mp hx2_mem with ⟨u2, hu2_mem, hu2_w⟩
    rcases List.append_of_mem hu2_mem with ⟨A2, B2, rfl⟩
    let P3 := A2 ++ B2
    have hP23_eq : ((A2 ++ u2 :: B2 : List (Fin (M - 1))) : Multiset (Fin (M - 1))) =
        ([u2] : Multiset (Fin (M - 1))) + (P3 : Multiset (Fin (M - 1))) := by
      rw [Multiset.coe_add]; exact Multiset.coe_eq_coe.mpr List.perm_middle
    have hP3m : (P3.map w : Multiset ℕ) = (L3 : Multiset ℕ) := by
      have h1 : (([u2] ++ P3).map w : Multiset ℕ) = ((x₂ :: L3 : List ℕ) : Multiset ℕ) := by
        have hp : ([u2] ++ P3).Perm (A2 ++ u2 :: B2) :=
          Multiset.coe_eq_coe.mp ((Multiset.coe_add [u2] P3).symm.trans hP23_eq.symm)
        exact (Multiset.coe_eq_coe.mpr (hp.map w)).trans hP23m
      rw [List.singleton_append, List.map_cons, hu2_w, ← Multiset.cons_coe, ← Multiset.cons_coe] at h1
      exact (Multiset.cons_inj_right x₂).mp h1
    have hP3s : (P3.map w).sum = L3.sum := by simpa using congrArg Multiset.sum hP3m
    have hP3l : P3.length = l₃ - 1 := by
      have := congrArg Multiset.card hP3m; simp [hL3l] at this; exact this
    have hPms : (P1 : Multiset (Fin (M - 1))) + ([u2] : Multiset (Fin (M - 1))) +
        (P3 : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
      rw [add_assoc, ← hP23_eq]; exact hPms1
    exact s5_originA1_apply_theta (l₁ := l₁) (l₂ := 2) (l₃ := l₃)
      (m0 := t - (M - 1)) (m1 := p - (l₁ + 1)) (m2 := q - (l₃ + 1))
      hM3 (by clear * - hl1; omega) (by decide) (by clear * - hl3; omega) (by clear * - hl13 hM3; omega)
      (Or.inr (Or.inr (Or.inr hd00_z)))
      b_cur c_in hblen hclen (fun it hit => (hb_all it hit).1) (fun it hit => (hc_all it hit).1)
      [] [] (by simp [(hb_all _ (List.getElem_mem _)).2]) (by simp [(hc_all _ (List.getElem_mem _)).2])
      (fun _ => []) (fun _ => [])
      (fun u => by simp [(hb_all _ (List.getElem_mem _)).2])
      (fun u => by simp [(hc_all _ (List.getElem_mem _)).2])
      js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
      P1 [u2] P3 (by clear * - hP1l hL1l; omega) rfl hP3l hPms
      (fun _ _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩)
      (fun _ _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩)
      (fun _ _ => ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩)
      (by simp; clear * - hMt hM3 hl1 hl3 hl13; omega)
      (by simp; clear * - hl1 hl1p; omega)
      (by simp; clear * - hl3 hl3q; omega)
      (by clear * - hsum_f hMt hM3 hl1p hl3q hl13; omega)
      (by simpa [w, hP1s] using hL1s) (by simp [w, hu2_w]; exact hx2s)
      (by change (P3.map w).sum ≤ _; rw [hP3s]; clear * - hL3s; omega)
      (by rw [hds_b, hds_c]; clear * - hd; omega)


private lemma s5_originA1_M4_sym {d t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (ht5 : 5 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = 4) (hclen : c_in.length = 4)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (js je : Fin 3) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = 3) (hebl : eb_int.length = 3) (hecl : ec_int.length = 3)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(by omega)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(by omega)).deg)
    (hpt : ∀ i (hi : i < 3),
      2 + d_int[i]'(by omega) + (if i = je.val then d_end else 0) + eb_int[i]'(by omega) =
        (b_cur[i + 1]'(by omega)).deg ∧
      2 + d_int[i]'(by omega) + (if i = js.val then d_start else 0) + ec_int[i]'(by omega) =
        (c_in[i + 1]'(by omega)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hdom_d00 : 0 < d_00 → ∀ i (hi : i < 3), eb_int[i]'(by omega) + ec_int[i]'(by omega) ≤ eb0 + ec0)
    (hO0_z : (b_cur[0]'(by omega)).dF + (c_in[0]'(by omega)).dF = 0)
    (hW0_z : eb0 + ec0 = 0)
    (hcost : ∀ u : Fin 3,
      1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = t - 2)
    (hd : d = t + t + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (t) (t) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hd00_z : d_00 = 0 := by
    by_contra hpos
    have h0 := hdom_d00 (by omega) 0 (by decide)
    have h1 := hdom_d00 (by omega) 1 (by decide)
    have h2 := hdom_d00 (by omega) 2 (by decide)
    rcases List.length_eq_three.mp hebl with ⟨a0, a1, a2, ha⟩
    rcases List.length_eq_three.mp hecl with ⟨b0', b1', b2', hb⟩
    simp [ha, hb] at h0 h1 h2 heb_tot hec_tot
    clear * - h0 h1 h2 heb_tot hec_tot hW0_z hb1 hc1; omega
  have hnil_of_dF0 : ∀ (side : Bool) (it : S5Item), it.valid side → it.dF = 0 → it.ops = [] := by
    intro side it hv hd0
    cases h : it.ops with
    | nil => rfl
    | cons op r =>
      exfalso
      have hopv : s5OpValid op := by have := hv.2; rw [h] at this; exact this.2.1
      have hpos : 1 ≤ s5OpDF op := by
        cases op with
        | partC y k => simp [s5OpValid] at hopv; simp [s5OpDF]; omega
        | loop12 _ => simp [s5OpDF]; omega
        | pairW _ _ _ _ => simp [s5OpDF]; omega
        | attachC _ _ => simp [s5OpDF]
        | pairC _ _ _ _ => simp [s5OpDF]; omega
        | attachW _ _ => simp [s5OpDF]
        | b2c1 _ => simp [s5OpDF]; omega
      simp [S5Item.dF, h, s5OpsDF] at hd0; omega
  have hb0_ops : (b_cur[0]'(by omega)).ops = [] :=
    hnil_of_dF0 true _ (hb_all _ (List.getElem_mem _)) (by omega)
  have hc0_ops : (c_in[0]'(by omega)).ops = [] :=
    hnil_of_dF0 false _ (hc_all _ (List.getElem_mem _)) (by omega)
  let wOpsI : Fin 3 → List (S5Op × Fin 3) := fun u => (b_cur[u.val + 1]'(by omega)).ops.map (fun op => (op, u))
  let cOpsI : Fin 3 → List (S5Op × Fin 3) := fun u => (c_in[u.val + 1]'(by omega)).ops.map (fun op => (op, u))
  let m0 := eb_int[0]'(by omega) + ec_int[0]'(by omega)
  let m1 := eb_int[1]'(by omega) + ec_int[1]'(by omega)
  let m2 := eb_int[2]'(by omega) + ec_int[2]'(by omega)
  have hmap_op : ∀ (L : List S5Op) (u f : Fin 3),
      ((L.map (fun op => (op, u))).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum =
      if u = f then s5OpsDF L else 0 := by
    intro L u f; induction L with
    | nil => simp [s5OpsDF]
    | cons op r ih => simp only [List.map_cons, List.sum_cons, s5OpsDF, ih]; split_ifs <;> omega
  have hW_sum : m0 + m1 + m2 = b₁ + c₁ := by
    rcases List.length_eq_three.mp hebl with ⟨a0, a1, a2, ha⟩
    rcases List.length_eq_three.mp hecl with ⟨b0', b1', b2', hb⟩
    dsimp only [m0, m1, m2]; simp [ha, hb] at heb_tot hec_tot ⊢
    clear * - heb_tot hec_tot hW0_z; omega
  have hPms : (([⟨0, by decide⟩] : List (Fin 3)) : Multiset (Fin 3)) +
      (([⟨1, by decide⟩] : List (Fin 3)) : Multiset (Fin 3)) +
      (([⟨2, by decide⟩] : List (Fin 3)) : Multiset (Fin 3)) =
      (List.finRange 3 : Multiset (Fin 3)) := by decide
  have hF_eval : ∀ f : Fin 3,
      (∑ u : Fin 3, ((wOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin 3, ((cOpsI u).map (fun z => if z.2 = f then s5OpDF z.1 else 0)).sum) =
      (b_cur[f.val + 1]'(by omega)).dF + (c_in[f.val + 1]'(by omega)).dF := by
    intro f; dsimp only [wOpsI, cOpsI, S5Item.dF]
    simp_rw [hmap_op]; simp
  exact s5_originA1_apply_theta (l₁ := 2) (l₂ := 2) (l₃ := 2) (m0 := m0) (m1 := m1) (m2 := m2)
    (by decide) (by decide) (by decide) (by decide) rfl (Or.inr (Or.inr (Or.inr hd00_z)))
    b_cur c_in hblen hclen hb_all hc_all [] [] (by simp [hb0_ops]) (by simp [hc0_ops])
    wOpsI cOpsI (fun u => by simp [wOpsI, Function.comp_def]) (fun u => by simp [cOpsI, Function.comp_def])
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
    [⟨0, by decide⟩] [⟨1, by decide⟩] [⟨2, by decide⟩] rfl rfl rfl hPms
    (fun u hu => by simp at hu; subst hu; constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact Or.inl rfl))
    (fun u hu => by simp at hu; subst hu; constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact Or.inl rfl))
    (fun u hu => by simp at hu; subst hu; constructor <;> (intro p hp; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; exact Or.inl rfl))
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h0 : (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((wOpsI u).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) +
            (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((cOpsI u).map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum) =
            (b_cur[1]'(by omega)).dF + (c_in[1]'(by omega)).dF := hF_eval 0
        have hc0 := hcost 0; simp only [Fin.val_zero, zero_add] at hc0; dsimp only [m0] at *
        clear * - h0 hc0 ht5; omega)
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h1 : (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((wOpsI u).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) +
            (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((cOpsI u).map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum) =
            (b_cur[2]'(by omega)).dF + (c_in[2]'(by omega)).dF := hF_eval 1
        have hc1' := hcost 1; simp only [Fin.val_one, Nat.reduceAdd] at hc1'; dsimp only [m1] at *
        clear * - h1 hc1' ht5; omega)
    (by simp only [List.map_nil, List.sum_nil, add_zero]
        have h2 : (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((wOpsI u).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) +
            (∑ u : Fin (2 + 2 + 2 - 2 - 1), ((cOpsI u).map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum) =
            (b_cur[3]'(by omega)).dF + (c_in[3]'(by omega)).dF := hF_eval 2
        have hc2 := hcost 2; simp only [Fin.val_two, Nat.reduceAdd] at hc2; dsimp only [m2] at *
        clear * - h2 hc2 ht5; omega)
    hW_sum
    (by simp [m0]) (by simp [m1]) (by simp [m2]) hd


private lemma s5_originA1_box_apply {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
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
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hpl0_fst : (pl0.map Prod.fst : Multiset S5Op) =
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fst : (pl1.map Prod.fst : Multiset S5Op) =
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl3_fst : (pl3.map Prod.fst : Multiset S5Op) =
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fac : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1)
    (hpl3_fac : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    (hF0_lo : (t - M) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hF0_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ t - M)
    (hF1_lo : (p - 1 - P1_nt.length) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hF1_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum ≤ p - 1 - P1_nt.length)
    (hF2_lo : (q - 1 - P3_nt.length) - ((eb0 + ec0) +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hF2_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum ≤ q - 1 - P3_nt.length)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hop_pos := s5_op_df_ge1
  have hsplit_ops := s5_ops_split_2_1
  let ops0_all := (b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops
  let ops1_all := (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops3_all := (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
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
  have hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops = [] ∧ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops = [] := by
    intro u hu
    have hz := hcl_z u hu
    constructor
    · cases h : (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops with
      | nil => rfl
      | cons op r =>
        exfalso; have := hop_pos true _ (hb_all _ (List.getElem_mem _)) op (by rw [h]; simp)
        simp [S5Item.dF, h, s5OpsDF] at hz; clear * - this hz; omega
    · cases h : (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops with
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
    have h0 : s5OpsDF ops0_all = (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF := happ_df _ _
    have h1 : s5OpsDF ops1_all = (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum := by
      dsimp only [ops1_all]; rw [hflat_df, List.map_map]; congr 1
      exact List.map_congr_left (fun u _ => happ_df _ _)
    have h3 : s5OpsDF ops3_all = (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum := by
      dsimp only [ops3_all]; rw [hflat_df, List.map_map]; congr 1
      exact List.map_congr_left (fun u _ => happ_df _ _)
    have hcl_df : (cl.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; clear * - this; omega)
    have hsp_b : (b_cur[0]'(s5_lt0_len hblen hM3)).dF +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(s5_lt0_len hclen hM3)).dF +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hp_D := congrArg (fun m : Multiset (Fin (M - 1)) =>
      (m.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum) hpart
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


private lemma s5_originA1_box_apply_l2_eq2 {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t)
    (h00_ok : d_00 = 0 ∨ M = 3)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1))) (w : Fin (M - 1)) (fw : Fin 3)
    (hfw : fw = 1 ∨ fw = 2)
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + ({w} : Multiset (Fin (M - 1))) +
      (P3_nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hP1_hi : P1_nt.length + 2 + (if fw = 1 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0) ≤ p)
    (hP3_hi : P3_nt.length + 2 + (if fw = 2 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0) ≤ q)
    (pl0 pl1 pl3 : List (S5Op × Fin 3))
    (hpl0_fst : (pl0.map Prod.fst : Multiset S5Op) =
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fst : (pl1.map Prod.fst : Multiset S5Op) =
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl3_fst : (pl3.map Prod.fst : Multiset S5Op) =
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (2 ≤ s5OpDF op)) : Multiset S5Op))
    (hpl1_fac : ∀ z ∈ pl1, z.2 = 0 ∨ z.2 = 1)
    (hpl3_fac : ∀ z ∈ pl3, z.2 = 0 ∨ z.2 = 2)
    (hF0_lo : (t - M + 1) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum)
    (hF0_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 0 then s5OpDF z.1 else 0)).sum ≤ t - M + 1)
    (hF1_lo : (p - 2 - P1_nt.length - (if fw = 1 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0)) - ((eb0 + ec0) +
      (P1_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum)
    (hF1_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
      (pl1.map (fun z : S5Op × Fin 3 => if z.2 = 1 then s5OpDF z.1 else 0)).sum ≤
      p - 2 - P1_nt.length - (if fw = 1 then
        (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
        (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0))
    (hF2_lo : (q - 2 - P3_nt.length - (if fw = 2 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0)) - ((eb0 + ec0) +
      (P3_nt.map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum +
      (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length +
      (((P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter
        (fun op : S5Op => decide (s5OpDF op = 1))).length + cl.length) ≤
      (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum)
    (hF2_hi : (pl0.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
      (pl3.map (fun z : S5Op × Fin 3 => if z.2 = 2 then s5OpDF z.1 else 0)).sum ≤
      q - 2 - P3_nt.length - (if fw = 2 then
        (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
        (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have _ := hp2; have _ := hq3
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let Dw := (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF
  let Ww := W w
  let W0 := eb0 + ec0
  let W1 := (P1_nt.map W).sum
  let W3 := (P3_nt.map W).sum
  let ops0_all := (b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops
  let ops1_all := (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops3_all := (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let u0L := ops0_all.filter (fun op => decide (s5OpDF op = 1))
  let u1L := ops1_all.filter (fun op => decide (s5OpDF op = 1))
  let u3L := ops3_all.filter (fun op => decide (s5OpDF op = 1))
  let F0 := (pl0.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl1.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum +
    (pl3.map (fun z => if z.2 = 0 then s5OpDF z.1 else 0)).sum
  let F1 := (pl0.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum +
    (pl1.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum
  let F2 := (pl0.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum +
    (pl3.map (fun z => if z.2 = 2 then s5OpDF z.1 else 0)).sum
  have hop_pos := s5_op_df_ge1
  have hcl_ops_nil : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops = [] ∧ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops = [] := by
    intro u hu; have hz := hcl_z u hu
    constructor
    · cases h : (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops with
      | nil => rfl
      | cons op _ => exfalso; have := hop_pos true _ (hb_all _ (List.getElem_mem _)) op (by rw [h]; simp)
                     simp [S5Item.dF, h, s5OpsDF] at hz; clear * - this hz; omega
    · cases h : (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops with
      | nil => rfl
      | cons op _ => exfalso; have := hop_pos false _ (hc_all _ (List.getElem_mem _)) op (by rw [h]; simp)
                     simp [S5Item.dF, h, s5OpsDF] at hz; clear * - this hz; omega
  have hsplit_ops := s5_ops_split_2_1
  have hW_tot : W0 + W1 + Ww + W3 = b₁ + c₁ := by
    have hcl_W : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; dsimp only [W]; clear * - this; omega)
    have hp_W := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_coe, Multiset.sum_coe] at hp_W
    rw [hcl_W, add_zero] at hp_W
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
    rw [hfr_W] at hp_W; dsimp only [W0, W1, Ww, W3]; clear * - hp_W heb_tot hec_tot; omega
  have hD_tot : s5OpsDF ops0_all + s5OpsDF ops1_all + Dw + s5OpsDF ops3_all = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
      clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
    have hflat : ∀ L : List (Fin (M - 1)),
        s5OpsDF (L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten =
        (L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum := by
      intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
        simp only [List.map_cons, List.flatten_cons, List.sum_cons, happ, ih]; rfl
    have h0 : s5OpsDF ops0_all = (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF := happ _ _
    have h1 := hflat P1_nt; have h3 := hflat P3_nt
    have hcl_df : (cl.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; clear * - this; omega)
    have hsp_b : (b_cur[0]'(s5_lt0_len hblen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(s5_lt0_len hclen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hp_D := congrArg (fun m : Multiset (Fin (M - 1)) =>
      (m.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_coe, Multiset.sum_coe] at hp_D
    rw [hcl_df, add_zero, hadd (List.finRange (M - 1))] at hp_D
    rw [h0, h1, h3]; dsimp only [Dw]; clear * - hp_D hsp_b hsp_c; omega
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
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; rcases hpl1_fac z hz with h | h <;> simp [h])
  have hpl3_z1 : (pl3.map (fun z => if z.2 = 1 then s5OpDF z.1 else 0)).sum = 0 :=
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨z, hz, rfl⟩; rcases hpl3_fac z hz with h | h <;> simp [h])
  have hsp0 := hsplit_ops ops0_all (fun op hop => by
    rcases List.mem_append.mp hop with h | h; exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hsp1 := hsplit_ops ops1_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hLm, hopL⟩; rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopL with h | h; exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hsp3 := hsplit_ops ops3_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨L, hLm, hopL⟩; rcases List.mem_map.mp hLm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopL with h | h; exact hop_pos true _ (hb_all _ (List.getElem_mem _)) op h
    exact hop_pos false _ (hc_all _ (List.getElem_mem _)) op h)
  have hF_tot : F0 + F1 + F2 + u0L.length + u1L.length + u3L.length + Dw = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have h0 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl0_fst
    have h1 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl1_fst
    have h3 := congrArg (fun m : Multiset S5Op => (m.map s5OpDF).sum) hpl3_fst
    simp only [Multiset.map_coe, Multiset.sum_coe] at h0 h1 h3
    have hs0 := hsum_pl3 pl0; have hs1 := hsum_pl3 pl1; have hs3 := hsum_pl3 pl3
    rw [hpl1_z2, add_zero] at hs1; rw [hpl3_z1, add_zero] at hs3
    dsimp only [F0, F1, F2, u0L, u1L, u3L, ops0_all, ops1_all, ops3_all] at *
    clear * - h0 h1 h3 hs0 hs1 hs3 hsp0 hsp1 hsp3 hD_tot; omega
  have hpart_len : P1_nt.length + 1 + P3_nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart; simp at this; clear * - this; omega
  let lw1 := if fw = 1 then Dw + Ww else 0
  let lw2 := if fw = 2 then Dw + Ww else 0
  have hlw_sum : lw1 + lw2 = Dw + Ww := by
    dsimp only [lw1, lw2]; rcases hfw with rfl | rfl <;> simp
  rcases s5_hall3_tokens_1_clean (hi0 := t - M + 1) (hi1 := p - 2 - P1_nt.length - lw1)
      (hi2 := q - 2 - P3_nt.length - lw2) (F0 := F0) (F1 := F1) (F2 := F2) (D_gt1 := F0 + F1 + F2)
      (W0 := W0) (W1 := W1) (W3 := W3) (u0 := u0L.length) (u1 := u1L.length) (u3 := u3L.length)
      (n0 := cl.length) rfl
      (by clear * - hsum_f hF_tot hW_tot hpart_len hMt1 hP1_hi hP3_hi hlw_sum hp2 hq3 hM3
          dsimp only [lw1, lw2, Dw, Ww, W] at *; omega)
      hF0_hi (by simpa [lw1, Dw, Ww, W] using hF1_hi) (by simpa [lw2, Dw, Ww, W] using hF2_hi)
      (by clear * - hF0_lo; dsimp only [F0, W0, W1, W3, u0L, u1L, u3L, ops0_all, ops1_all, ops3_all, W]; omega)
      (by clear * - hF1_lo; dsimp only [F1, W0, W1, u0L, u1L, ops0_all, ops1_all, W, lw1, Dw, Ww]; omega)
      (by clear * - hF2_lo; dsimp only [F2, W0, W3, u0L, u3L, ops0_all, ops3_all, W, lw2, Dw, Ww]; omega) with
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
  rcases s5_box_l2_eq2_split_ops hM3 b_cur c_in hblen hclen P1_nt P3_nt cl w fw hpart hcl_ops_nil
      (pl0 ++ pl0_1) (pl1 ++ pl1_1) (pl3 ++ pl3_1) hbag0_fst hbag1_fst hbag3_fst
      (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hpl1_fac p h; exact hpl11_fac p h)
      (fun p hp => by rcases List.mem_append.mp hp with h | h; exact hpl3_fac p h; exact hpl31_fac p h) with
    ⟨wOps0, cOps0, wOpsI, cOpsI, hw0_fst, hc0_fst, hwI_fst, hcI_fst, hP1_fac, hw_fac, hP3_fac, hcl_opsI,
     hsum_face_0, hsum_face_I⟩
  let cl1 := cl.take n0_1; let cl3 := cl.drop n0_1
  let P1 := P1_nt ++ cl1; let P3 := P3_nt ++ cl3
  have hcl1_len : cl1.length = n0_1 := by simp [cl1]; clear * - hn0_sum; omega
  have hcl3_len : cl3.length = n0_3 := by simp [cl3]; clear * - hn0_sum; omega
  have hPms : (P1 : Multiset (Fin (M - 1))) + (([w] : List (Fin (M - 1))) : Multiset (Fin (M - 1))) +
      (P3 : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have hsp : (cl1 : Multiset (Fin (M - 1))) + (cl3 : Multiset (Fin (M - 1))) = (cl : Multiset (Fin (M - 1))) := by
      rw [Multiset.coe_add, List.take_append_drop]
    dsimp only [P1, P3]; calc _ = (P1_nt : Multiset _) + ({w} : Multiset _) + (P3_nt : Multiset _) +
          ((cl1 : Multiset _) + (cl3 : Multiset _)) := by simp only [← Multiset.coe_add, Multiset.coe_singleton]; abel
      _ = _ := by rw [hsp]; exact hpart
  have hP13_len : P1.length + 1 + P3.length = M - 1 := by
    have := congrArg Multiset.card hPms; simp at this; clear * - this; omega
  have hcl_W_fn : ∀ L : List (Fin (M - 1)), (∀ u ∈ L, u ∈ cl) → (L.map W).sum = 0 := fun L hL =>
    List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u (hL u hu); dsimp only [W]; clear * - this; omega)
  let m1' := m1 + (if fw = 1 then Ww else 0)
  let m2' := m2 + (if fw = 2 then Ww else 0)
  have h00_th : P1.length + 1 = 1 ∨ (2 : ℕ) = 1 ∨ P3.length + 1 = 1 ∨ d_00 = 0 := by
    rcases h00_ok with hd0 | hM3eq
    · exact Or.inr (Or.inr (Or.inr hd0))
    · have : P1.length = 0 ∨ P3.length = 0 := by clear * - hP13_len hM3eq; omega
      rcases this with h | h; exact Or.inl (by simp [h]); exact Or.inr (Or.inr (Or.inl (by simp [h])))
  exact s5_originA1_apply_theta (l₁ := P1.length + 1) (l₂ := 2) (l₃ := P3.length + 1)
    (m0 := m0) (m1 := m1') (m2 := m2') hM3 (by clear * - ; omega) (by decide) (by clear * - ; omega)
    (by clear * - hP13_len hM3; omega) h00_th
    b_cur c_in hblen hclen hb_all hc_all wOps0 cOps0 hw0_fst hc0_fst
    wOpsI cOpsI hwI_fst hcI_fst js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
    heb_tot hec_tot hjs_ne P1 [w] P3 (by clear * - ; omega) rfl (by clear * - ; omega) hPms
    (fun u hu => by
      rcases List.mem_append.mp hu with h1 | hc1'
      · exact ⟨fun p hp => by rcases (hP1_fac u h1).1 p hp with h | h <;> simp [h],
          fun p hp => by rcases (hP1_fac u h1).2 p hp with h | h <;> simp [h]⟩
      · have h0 := hcl_opsI u (List.mem_of_mem_take hc1'); simp [h0.1, h0.2])
    (fun u hu => by simp at hu; subst hu; exact ⟨fun p hp => by rw [hw_fac.1 p hp]; rcases hfw with rfl | rfl <;> simp, fun p hp => by rw [hw_fac.2 p hp]; rcases hfw with rfl | rfl <;> simp⟩)
    (fun u hu => by
      rcases List.mem_append.mp hu with h3 | hc3'
      · exact ⟨fun p hp => by rcases (hP3_fac u h3).1 p hp with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])],
          fun p hp => by rcases (hP3_fac u h3).2 p hp with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]⟩
      · have h0 := hcl_opsI u (List.mem_of_mem_drop hc3'); simp [h0.1, h0.2])
    (by have h0 := hsum_face_0 0; have hI := hsum_face_I 0
        have hfw0 : fw ≠ 0 := by rcases hfw with rfl | rfl <;> decide
        simp only [List.map_append, List.sum_append, if_neg hfw0, add_zero] at h0 hI
        rw [h01_0] at h0; rw [h11_0, h31_0] at hI
        dsimp only [F0] at hF0_eq; clear * - h0 hI hF0_eq hP13_len hMt1 hM3; omega)
    (by have h0 := hsum_face_0 1; have hI := hsum_face_I 1
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_1] at h0; rw [h11_1, hpl3_z1, h31_other 1 (by decide) (by decide)] at hI
        have hP1l : P1.length = P1_nt.length + n0_1 := by simp [P1, hcl1_len]
        dsimp only [F1, m1', lw1, Dw, Ww, W] at hF1_eq hP1_hi ⊢
        rcases hfw with rfl | rfl <;> (simp at hI hF1_eq hP1_hi ⊢; clear * - h0 hI hF1_eq hP1l hP1_hi hp2; omega))
    (by have h0 := hsum_face_0 2; have hI := hsum_face_I 2
        simp only [List.map_append, List.sum_append] at h0 hI
        rw [h01_2] at h0; rw [hpl1_z2, h11_other 2 (by decide) (by decide), h31_2] at hI
        have hP3l : P3.length = P3_nt.length + n0_3 := by simp [P3, hcl3_len]
        dsimp only [F2, m2', lw2, Dw, Ww, W] at hF2_eq hP3_hi ⊢
        rcases hfw with rfl | rfl <;> (simp at hI hF2_eq hP3_hi ⊢; clear * - h0 hI hF2_eq hP3l hP3_hi hq3; omega))
    (by dsimp only [m1', m2']; rcases hfw with rfl | rfl <;> (simp; clear * - hm_sum hW_tot; omega))
    (by change (P1.map W).sum ≤ m0 + m1'
        simp only [P1, List.map_append, List.sum_append, hcl_W_fn cl1 (fun u hu => List.mem_of_mem_take hu), add_zero]
        dsimp only [m1']; clear * - hW1_le; omega)
    (by change Ww ≤ m1' + m2'
        dsimp only [m1', m2']; rcases hfw with rfl | rfl <;> (simp; clear * - ; omega))
    (by change (P3.map W).sum ≤ m2' + m0
        simp only [P3, List.map_append, List.sum_append, hcl_W_fn cl3 (fun u hu => List.mem_of_mem_drop hu), add_zero]
        dsimp only [m2']; clear * - hW3_le; omega)
    hd


private lemma s5_dm2_apply_part {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hP1_sum : (P1_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + p - 1)
    (hP3_sum : (P3_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + q - 1)
    (hno_par :
      let W : Fin (M - 1) → ℕ := fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
      let ops0 := ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops)
      let ops1 := (P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
      let ops3 := (P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
      let k1 := (ops1.filter (fun op : S5Op => decide (2 ≤ s5OpDF op))).length
      let k3 := (ops3.filter (fun op : S5Op => decide (2 ≤ s5OpDF op))).length
      let u0 := (ops0.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let u1 := (ops1.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let u3 := (ops3.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let W0 := eb0 + ec0; let W1 := (P1_nt.map W).sum; let W3 := (P3_nt.map W).sum
      let hi0 := t - M; let hi1 := p - 1 - P1_nt.length; let hi2 := q - 1 - P3_nt.length
      ¬ (W0 + W1 + u0 + u1 + cl.length = 0 ∧ hi1 % 2 = 1) ∧
      ¬ (W0 + W3 + u0 + u3 + cl.length = 0 ∧ hi2 % 2 = 1) ∧
      ¬ (hi1 + W0 + W3 + u0 + u3 = 0 ∧ (hi0 - (W0 + W1 + W3 + u0 + u1 + u3)) % 2 = 1 ∧
        (hi2 - (W0 + W3 + u0 + u3 + cl.length)) % 2 = 1) ∧
      ¬ (hi2 + W0 + W1 + u0 + u1 = 0 ∧ (hi0 - (W0 + W1 + W3 + u0 + u1 + u3)) % 2 = 1 ∧
        (hi1 - (W0 + W1 + u0 + u1 + cl.length)) % 2 = 1) ∧
      ¬ (hi0 + hi1 = 2 * k1 ∧ hi0 % 2 = 1) ∧
      ¬ (hi0 + hi2 = 2 * k3 ∧ hi0 % 2 = 1))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let ops0_all := (b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops
  let ops1_all := (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops3_all := (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops0 := ops0_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let ops1 := ops1_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let ops3 := ops3_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let u0 := (ops0_all.filter (fun op => decide (s5OpDF op = 1))).length
  let u1 := (ops1_all.filter (fun op => decide (s5OpDF op = 1))).length
  let u3 := (ops3_all.filter (fun op => decide (s5OpDF op = 1))).length
  have hop_bd := s5_ops_split_le2
  have hop_pos := s5_op_df_ge1
  have h0b := hop_bd ops0_all (fun op hop => by
    rcases List.mem_append.mp hop with h | h
    · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
    · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)
  have h1b := hop_bd ops1_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨K, hKm, hopK⟩; rcases List.mem_map.mp hKm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopK with h | h
    · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
    · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)
  have h3b := hop_bd ops3_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨K, hKm, hopK⟩; rcases List.mem_map.mp hKm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopK with h | h
    · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
    · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)
  have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
    clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
  have hflat : ∀ L : List (Fin (M - 1)),
      s5OpsDF (L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten =
      (L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum := by
    intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
      simp only [List.map_cons, List.flatten_cons, List.sum_cons, happ, ih]; rfl
  have hcost_sp : ∀ L : List (Fin (M - 1)),
      (L.map (fun u => 1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) + W u)).sum =
      L.length + (L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum + (L.map W).sum := by
    intro L; induction L with | nil => simp | cons a r ih => simp [ih]; omega
  have hW_tot : (eb0 + ec0) + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁ := by
    have hcl_W : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; dsimp only [W]; clear * - this; omega)
    have hp_W := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_W
    rw [hcl_W, add_zero] at hp_W
    have h1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
      congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
    have h2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
      congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    rw [show ((List.finRange (M - 1)).map W).sum = _ from hadd _ _ _, h1, h2] at hp_W
    clear * - hp_W heb_tot hec_tot; omega
  have hD_tot : s5OpsDF ops0_all + s5OpsDF ops1_all + s5OpsDF ops3_all = s5ItemsDF b_cur + s5ItemsDF c_in := by
    have hcl_df : (cl.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = 0 :=
      List.sum_eq_zero (fun x hx => by rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; clear * - this; omega)
    have hsp_b : (b_cur[0]'(s5_lt0_len hblen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(s5_lt0_len hclen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hp_D := congrArg (fun m : Multiset (Fin (M - 1)) =>
      (m.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_D
    rw [hcl_df, add_zero, hadd (List.finRange (M - 1))] at hp_D
    have h0 : s5OpsDF ops0_all = (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF :=
      happ _ _
    rw [h0, hflat P1_nt, hflat P3_nt]
    clear * - hp_D hsp_b hsp_c; omega
  have hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart; simp at this; clear * - this; omega
  have hB1 : 2 * ops1.length + (P1_nt.map W).sum + u1 ≤ (t - M) + (p - 1 - P1_nt.length) := by
    have hc := hcost_sp P1_nt; have hf := hflat P1_nt; have h1b2 := h1b.2
    dsimp only [W, ops1, u1, ops1_all] at h1b2 hc hf hP1_sum ⊢
    clear * - hP1_sum hc hf h1b2 hP1_len hp2; omega
  have hB3 : 2 * ops3.length + (P3_nt.map W).sum + u3 ≤ (t - M) + (q - 1 - P3_nt.length) := by
    have hc := hcost_sp P3_nt; have hf := hflat P3_nt; have h3b2 := h3b.2
    dsimp only [W, ops3, u3, ops3_all] at h3b2 hc hf hP3_sum ⊢
    clear * - hP3_sum hc hf h3b2 hP3_len hq3; omega
  rcases s5_exact2_cond_of_part (hi0 := t - M) (hi1 := p - 1 - P1_nt.length) (hi2 := q - 1 - P3_nt.length)
      (k0 := ops0.length) (k1 := ops1.length) (k3 := ops3.length)
      (W0 := eb0 + ec0) (W1 := (P1_nt.map W).sum) (W3 := (P3_nt.map W).sum)
      (u0 := u0) (u1 := u1) (u3 := u3) (n0 := cl.length)
      (by clear * - hMt1; omega) (by clear * - hW_tot hb1 hc1; omega)
      (by clear * - hpart_len hMpq hP1_len hP3_len hp2 hq3 hM3; omega)
      (by dsimp only [ops0, ops1, ops3, u0, u1, u3] at h0b h1b h3b ⊢
          clear * - hsum_f hD_tot h0b h1b h3b hW_tot hpart_len hMt1 hP1_len hP3_len hp2 hq3 hM3; omega)
      hB1 hB3 hno_par.1 hno_par.2.1 hno_par.2.2.1 hno_par.2.2.2.1 hno_par.2.2.2.2.1 hno_par.2.2.2.2.2 with
    ⟨hL0, hL1, hL2, hlo, hhi⟩
  rcases s5_place_2ops_exact ops0 ops1 ops3 h0b.1 h1b.1 h3b.1 hL0 hL1 hL2 hlo hhi with
    ⟨pl0, pl1, pl3, hfst0, hfst1, hfst3, hfac1, hfac3, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩
  exact s5_originA1_box_apply hM3 hp2 hq3 hMt1 b_cur c_in hblen hclen hb_all hc_all
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
    P1_nt P3_nt cl hpart hcl_z hP1_len hP3_len pl0 pl1 pl3
    (by rw [hfst0]) (by rw [hfst1]) (by rw [hfst3]) hfac1 hfac3
    h0lo h0hi h1lo h1hi h2lo h2hi hd


private lemma s5_dm2_apply_l2 {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t) (h00_ok : d_00 = 0 ∨ M = 3)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1))) (w : Fin (M - 1)) (fw : Fin 3) (hfw : fw = 1 ∨ fw = 2)
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + ({w} : Multiset (Fin (M - 1))) +
      (P3_nt : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hP1_hi : P1_nt.length + 2 + (if fw = 1 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0) ≤ p)
    (hP3_hi : P3_nt.length + 2 + (if fw = 2 then
      (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF +
      (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) else 0) ≤ q)
    (hcond :
      let W : Fin (M - 1) → ℕ := fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
      let Dw := (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF
      let ops0 := ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops)
      let ops1 := (P1_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
      let ops3 := (P3_nt.map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
      let k0 := (ops0.filter (fun op : S5Op => decide (2 ≤ s5OpDF op))).length
      let k1 := (ops1.filter (fun op : S5Op => decide (2 ≤ s5OpDF op))).length
      let k3 := (ops3.filter (fun op : S5Op => decide (2 ≤ s5OpDF op))).length
      let u0 := (ops0.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let u1 := (ops1.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let u3 := (ops3.filter (fun op : S5Op => decide (s5OpDF op = 1))).length
      let W0 := eb0 + ec0; let W1 := (P1_nt.map W).sum; let W3 := (P3_nt.map W).sum
      let hi0 := t - M + 1
      let hi1 := p - 2 - P1_nt.length - (if fw = 1 then Dw + W w else 0)
      let hi2 := q - 2 - P3_nt.length - (if fw = 2 then Dw + W w else 0)
      let lo0 := hi0 - (W0 + W1 + W3 + u0 + u1 + u3)
      let lo1 := hi1 - (W0 + W1 + u0 + u1 + cl.length)
      let lo2 := hi2 - (W0 + W3 + u0 + u3 + cl.length)
      (lo0 + 1) / 2 ≤ hi0 / 2 ∧
      (lo1 + 1) / 2 ≤ min (hi1 / 2) (k0 + k1) ∧
      (lo2 + 1) / 2 ≤ min (hi2 / 2) (k0 + k3) ∧
      (lo0 + 1) / 2 + (lo1 + 1) / 2 + (lo2 + 1) / 2 ≤ k0 + k1 + k3 ∧
      k0 + k1 + k3 ≤ hi0 / 2 + min (hi1 / 2) (k0 + k1) + min (hi2 / 2) (k0 + k3))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  let ops0_all := (b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops
  let ops1_all := (P1_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops3_all := (P3_nt.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten
  let ops0 := ops0_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let ops1 := ops1_all.filter (fun op => decide (2 ≤ s5OpDF op))
  let ops3 := ops3_all.filter (fun op => decide (2 ≤ s5OpDF op))
  have hop_pos : ∀ (side : Bool) (it : S5Item), it.valid side → ∀ op ∈ it.ops, 1 ≤ s5OpDF op := by
    intro side it hv op hop
    have hopv := ((s5e1_s5OpsValid_iff side it.ops).mp hv.2 op hop).2
    cases op with
    | partC y k => simp [s5OpValid] at hopv; simp [s5OpDF]; omega
    | loop12 _ => simp [s5OpDF]; omega | pairW _ _ _ _ => simp [s5OpDF]; omega | attachC _ _ => simp [s5OpDF]
    | pairC _ _ _ _ => simp [s5OpDF]; omega | attachW _ _ => simp [s5OpDF] | b2c1 _ => simp [s5OpDF]; omega
  have h2eq : ∀ (L : List S5Op), (∀ op ∈ L, s5OpDF op ≤ 2) →
      ∀ op ∈ L.filter (fun op => decide (2 ≤ s5OpDF op)), s5OpDF op = 2 := fun L hL op hop => by
    have h := List.mem_filter.mp hop; have := hL op h.1; simp at h; omega
  have h0b := h2eq ops0_all (fun op hop => by
    rcases List.mem_append.mp hop with h | h; exact h2_b _ (List.getElem_mem _) op h; exact h2_c _ (List.getElem_mem _) op h)
  have h1b := h2eq ops1_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨K, hKm, hopK⟩; rcases List.mem_map.mp hKm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopK with h | h; exact h2_b _ (List.getElem_mem _) op h; exact h2_c _ (List.getElem_mem _) op h)
  have h3b := h2eq ops3_all (fun op hop => by
    rcases List.mem_flatten.mp hop with ⟨K, hKm, hopK⟩; rcases List.mem_map.mp hKm with ⟨u, _, rfl⟩
    rcases List.mem_append.mp hopK with h | h; exact h2_b _ (List.getElem_mem _) op h; exact h2_c _ (List.getElem_mem _) op h)
  rcases hcond with ⟨hL0, hL1, hL2, hlo, hhi⟩
  rcases s5_place_2ops_exact ops0 ops1 ops3 h0b h1b h3b hL0 hL1 hL2 hlo hhi with
    ⟨pl0, pl1, pl3, hfst0, hfst1, hfst3, hfac1, hfac3, h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩
  exact s5_originA1_box_apply_l2_eq2 hM3 hp2 hq3 hMt1 h00_ok b_cur c_in hblen hclen hb_all hc_all
    js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
    P1_nt P3_nt cl w fw hfw hpart hcl_z hP1_hi hP3_hi pl0 pl1 pl3
    (by rw [hfst0]) (by rw [hfst1]) (by rw [hfst3]) hfac1 hfac3
    h0lo h0hi h1lo h1hi h2lo h2hi hd


private lemma s5_dm2_W0z_side_repair {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (h00_ok : d_00 = 0 ∨ M = 3)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hnt_ge2 : ∀ u ∈ P1_nt ++ P3_nt, 1 ≤ (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hP1_sum : (P1_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + p - 1)
    (hP3_sum : (P3_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + q - 1)
    (hW0z : eb0 + ec0 = 0)
    (hu0z : (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length = 0)
    (hsep : (∃ y1 y2 : Fin (M - 1), y1 ∈ P3_nt ∧ y2 ∈ P3_nt ∧ y1 ≠ y2 ∧
      1 ≤ (eb_int[y1.val]'(hebl.symm ▸ y1.isLt) + ec_int[y1.val]'(hecl.symm ▸ y1.isLt)) +
        (((b_cur[y1.val + 1]'(s5_lt_succ_len hblen y1.isLt)).ops ++ (c_in[y1.val + 1]'(s5_lt_succ_len hclen y1.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
      1 ≤ (eb_int[y2.val]'(hebl.symm ▸ y2.isLt) + ec_int[y2.val]'(hecl.symm ▸ y2.isLt)) +
        (((b_cur[y2.val + 1]'(s5_lt_succ_len hblen y2.isLt)).ops ++ (c_in[y2.val + 1]'(s5_lt_succ_len hclen y2.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length) ∨
      (∃ x1 x2 : Fin (M - 1), x1 ∈ P1_nt ∧ x2 ∈ P1_nt ∧ x1 ≠ x2 ∧
      1 ≤ (eb_int[x1.val]'(hebl.symm ▸ x1.isLt) + ec_int[x1.val]'(hecl.symm ▸ x1.isLt)) +
        (((b_cur[x1.val + 1]'(s5_lt_succ_len hblen x1.isLt)).ops ++ (c_in[x1.val + 1]'(s5_lt_succ_len hclen x1.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
      1 ≤ (eb_int[x2.val]'(hebl.symm ▸ x2.isLt) + ec_int[x2.val]'(hecl.symm ▸ x2.isLt)) +
        (((b_cur[x2.val + 1]'(s5_lt_succ_len hblen x2.isLt)).ops ++ (c_in[x2.val + 1]'(s5_lt_succ_len hclen x2.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let D : Fin (M - 1) → ℕ := fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF
  let cost : Fin (M - 1) → ℕ := fun u => 1 + D u + W u
  let u1fn : Fin (M - 1) → ℕ := fun u =>
    (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  let kfn : Fin (M - 1) → ℕ := fun u =>
    (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length
  let ops0 := (b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops
  let k0 := (ops0.filter (fun op => decide (2 ≤ s5OpDF op))).length
  have hop_pos := s5_op_df_ge1
  have hflt_sp : ∀ (L : List S5Op), (∀ op ∈ L, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ 2) →
      2 * (L.filter (fun op => decide (2 ≤ s5OpDF op))).length +
        (L.filter (fun op => decide (s5OpDF op = 1))).length = s5OpsDF L := fun L hL =>
    (s5_ops_split_le2 L hL).2
  have hflat_flt : ∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
      (((L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter p_pred).length =
      (L.map (fun u => (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter p_pred).length)).sum := by
    intro p_pred L; induction L with | nil => simp | cons a r ih =>
      rw [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]
  have hu_sp : ∀ u : Fin (M - 1), 2 * kfn u + u1fn u = D u := fun u => by
    have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
      clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
    have h1 := hflt_sp ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops) (fun op hop => by
      rcases List.mem_append.mp hop with h | h
      · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
      · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)
    dsimp only [kfn, u1fn, D]; rw [S5Item.dF, S5Item.dF, ← happ]; exact h1
  have h0_sp : 2 * k0 = (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
    have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
      clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
    have h1 := hflt_sp ops0 (fun op hop => by
      rcases List.mem_append.mp hop with h | h
      · exact ⟨hop_pos true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
      · exact ⟨hop_pos false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)
    dsimp only [ops0] at hu0z h1; dsimp only [k0, ops0]; rw [hu0z, add_zero, happ] at h1; exact h1
  have hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1 := by
    have := congrArg Multiset.card hpart; simp at this; clear * - this; omega
  have hsum_all : (P1_nt.map cost).sum + (P3_nt.map cost).sum + cl.length + 2 * k0 = (p - 1) + (q - 1) + (t - M) := by
    have hcl_c : (cl.map (fun u => D u + W u)).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hcl_z u hu)
    have hsp_b : (b_cur[0]'(s5_lt0_len hblen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(s5_lt0_len hclen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hW1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
      congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
    have hW2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
      congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hce : ∀ l : List (Fin (M - 1)), (l.map cost).sum = l.length + (l.map (fun u => D u + W u)).sum := by
      intro l; induction l with | nil => simp | cons a r ih => simp [cost, ih]; omega
    have hp := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map (fun u => D u + W u)).sum) hpart
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp
    rw [hcl_c, add_zero, hadd (List.finRange (M - 1)) D W,
      hadd (List.finRange (M - 1)) (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF) (fun u => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF),
      hadd (List.finRange (M - 1)) (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt)) (fun u => ec_int[u.val]'(hecl.symm ▸ u.isLt)),
      hW1, hW2] at hp
    rw [hce P1_nt, hce P3_nt]
    clear * - hp hsp_b hsp_c h0_sp heb_tot hec_tot hW0z hsum_f hpart_len hMt1 hp2 hq3 hM3; omega
  have hcost_e : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum := by
    intro L; induction L with | nil => simp | cons a r ih => simp [cost, ← hu_sp a, ih]; omega
  by_cases hok0 :
      ¬ (eb0 + ec0 + (P1_nt.map W).sum + 0 + (P1_nt.map u1fn).sum + cl.length = 0 ∧ (p - 1 - P1_nt.length) % 2 = 1) ∧
      ¬ (eb0 + ec0 + (P3_nt.map W).sum + 0 + (P3_nt.map u1fn).sum + cl.length = 0 ∧ (q - 1 - P3_nt.length) % 2 = 1) ∧
      ¬ ((p - 1 - P1_nt.length) + (eb0 + ec0) + (P3_nt.map W).sum + 0 + (P3_nt.map u1fn).sum = 0 ∧
        ((t - M) - (eb0 + ec0 + (P1_nt.map W).sum + (P3_nt.map W).sum + 0 + (P1_nt.map u1fn).sum + (P3_nt.map u1fn).sum)) % 2 = 1 ∧
        ((q - 1 - P3_nt.length) - (eb0 + ec0 + (P3_nt.map W).sum + 0 + (P3_nt.map u1fn).sum + cl.length)) % 2 = 1) ∧
      ¬ ((q - 1 - P3_nt.length) + (eb0 + ec0) + (P1_nt.map W).sum + 0 + (P1_nt.map u1fn).sum = 0 ∧
        ((t - M) - (eb0 + ec0 + (P1_nt.map W).sum + (P3_nt.map W).sum + 0 + (P1_nt.map u1fn).sum + (P3_nt.map u1fn).sum)) % 2 = 1 ∧
        ((p - 1 - P1_nt.length) - (eb0 + ec0 + (P1_nt.map W).sum + 0 + (P1_nt.map u1fn).sum + cl.length)) % 2 = 1) ∧
      ¬ ((t - M) + (p - 1 - P1_nt.length) = 2 * (P1_nt.map kfn).sum ∧ (t - M) % 2 = 1) ∧
      ¬ ((t - M) + (q - 1 - P3_nt.length) = 2 * (P3_nt.map kfn).sum ∧ (t - M) % 2 = 1)
  · exact s5_dm2_apply_part hM3 hp2 hq3 hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
      js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
      P1_nt P3_nt cl hpart hcl_z hP1_len hP3_len hP1_sum hP3_sum
      (by simpa only [hflat_flt, hu0z] using hok0) hd
  · have hW13_sum : (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁ := by
      have h1 := hcost_e P1_nt; have h3 := hcost_e P3_nt
      have hp_W := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hpart
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp_W
      have hcl_W : (cl.map W).sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; have := hcl_z u hu; dsimp only [W]; omega)
      have hW1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
        congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
      have hW2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
        conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
        congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
      have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
          (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
        clear * - ; intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
      rw [hcl_W, add_zero, show ((List.finRange (M - 1)).map W).sum = _ from hadd _ _ _, hW1, hW2] at hp_W
      clear * - hp_W heb_tot hec_tot hW0z; omega
    have hwu_both_ok : ∀ (Q1 Q3 : List (Fin (M - 1))),
        1 ≤ (Q1.map W).sum + (Q1.map u1fn).sum → 1 ≤ (Q3.map W).sum + (Q3.map u1fn).sum →
        (Q1.map cost).sum ≤ (t - M) + p - 1 → (Q3.map cost).sum ≤ (t - M) + q - 1 →
        Q1.length ≤ p - 1 → Q3.length ≤ q - 1 →
        ¬ (eb0 + ec0 + (Q1.map W).sum + 0 + (Q1.map u1fn).sum + cl.length = 0 ∧ (p - 1 - Q1.length) % 2 = 1) ∧
        ¬ (eb0 + ec0 + (Q3.map W).sum + 0 + (Q3.map u1fn).sum + cl.length = 0 ∧ (q - 1 - Q3.length) % 2 = 1) ∧
        ¬ ((p - 1 - Q1.length) + (eb0 + ec0) + (Q3.map W).sum + 0 + (Q3.map u1fn).sum = 0 ∧
          ((t - M) - (eb0 + ec0 + (Q1.map W).sum + (Q3.map W).sum + 0 + (Q1.map u1fn).sum + (Q3.map u1fn).sum)) % 2 = 1 ∧
          ((q - 1 - Q3.length) - (eb0 + ec0 + (Q3.map W).sum + 0 + (Q3.map u1fn).sum + cl.length)) % 2 = 1) ∧
        ¬ ((q - 1 - Q3.length) + (eb0 + ec0) + (Q1.map W).sum + 0 + (Q1.map u1fn).sum = 0 ∧
          ((t - M) - (eb0 + ec0 + (Q1.map W).sum + (Q3.map W).sum + 0 + (Q1.map u1fn).sum + (Q3.map u1fn).sum)) % 2 = 1 ∧
          ((p - 1 - Q1.length) - (eb0 + ec0 + (Q1.map W).sum + 0 + (Q1.map u1fn).sum + cl.length)) % 2 = 1) ∧
        ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) ∧
        ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) := by
      intro Q1 Q3 hq1 hq3' hs1 hs3 hl1 hl3
      have hc1' := hcost_e Q1; have hc3' := hcost_e Q3
      refine ⟨by clear * - hq1; omega, by clear * - hq3'; omega, by clear * - hq3'; omega, by clear * - hq1; omega, ?_, ?_⟩ <;>
        (clear * - hq1 hq3' hs1 hs3 hl1 hl3 hc1' hc3' hp2 hq3; omega)
    have hnd_all : (P1_nt ++ P3_nt ++ cl).Nodup :=
      (Multiset.coe_eq_coe.mp (by simpa [Multiset.coe_add] using hpart)).nodup_iff.mpr (List.nodup_finRange _)
    have hnd1 : P1_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).1
    have hnd3 : P3_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
    have hP1_sum' : (P1_nt.map cost).sum ≤ (t - M) + p - 1 := hP1_sum
    have hP3_sum' : (P3_nt.map cost).sum ≤ (t - M) + q - 1 := hP3_sum
    have hW0_eq0 : eb0 + ec0 = 0 := by clear * - hW0z; omega
    rcases hsep with ⟨y1, y2, hy1, hy2, hyne, hwu1, hwu2⟩ | ⟨x1, x2, hx1, hx2, hxne, hwu1, hwu2⟩
    · have hwu3_ge2 : 2 ≤ (P3_nt.map W).sum + (P3_nt.map u1fn).sum := by
        have hle : (y1 ::ₘ {y2} : Multiset (Fin (M - 1))) ≤ (P3_nt : Multiset (Fin (M - 1))) := by
          rw [Multiset.le_iff_count]; intro u
          by_cases h1 : u = y1
          · subst h1; simp [hyne]; exact hy1
          · by_cases h2 : u = y2
            · subst h2; simp [Ne.symm hyne]; exact hy2
            · simp [h1, h2]
        rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := fun u => W u + u1fn u) hle) with ⟨rem, hrem⟩
        have hs := congrArg Multiset.sum hrem
        have hadd : ∀ l : List (Fin (M - 1)), (l.map (fun u => W u + u1fn u)).sum = (l.map W).sum + (l.map u1fn).sum := by
          intro l; induction l with | nil => simp | cons a r ih => simp [ih]; omega
        simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_cons,
          Multiset.sum_singleton, Multiset.map_coe, Multiset.sum_coe] at hs
        rw [hadd] at hs
        have h1' : 1 ≤ W y1 + u1fn y1 := hwu1
        have h2' : 1 ≤ W y2 + u1fn y2 := hwu2
        clear * - h1' h2' hs; omega
      have hwu1_z : (P1_nt.map W).sum + (P1_nt.map u1fn).sum = 0 := by
        by_contra hpos
        exact hok0 (hwu_both_ok P1_nt P3_nt (by omega) (by omega) hP1_sum hP3_sum hP1_len hP3_len)
      have hhi1_pos : 1 ≤ p - 1 - P1_nt.length := by
        by_contra h0
        have heq0 : p - 1 - P1_nt.length = 0 := by omega
        have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
        have hP3_sum' : (P3_nt.map cost).sum ≤ (t - M) + q - 1 := hP3_sum
        apply hok0
        refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
        · clear * - heq0; omega
        · clear * - hwu3_ge2 hP3_sum' hP3_len hhc3 hq3; omega
      let w := if cost y1 ≤ cost y2 then y1 else y2
      let w_oth := if cost y1 ≤ cost y2 then y2 else y1
      have hw_in : w ∈ P3_nt := by dsimp only [w]; split_ifs <;> assumption
      have hwo_in : w_oth ∈ P3_nt := by dsimp only [w_oth]; split_ifs <;> assumption
      have hw_ne : w ≠ w_oth := by dsimp only [w, w_oth]; split_ifs <;> [exact hyne; exact hyne.symm]
      have hw_le : cost w ≤ cost w_oth := by dsimp only [w, w_oth]; split_ifs <;> omega
      have hwu_w : 1 ≤ W w + u1fn w := by dsimp only [w, W, u1fn]; split_ifs <;> assumption
      have hwu_wo : 1 ≤ W w_oth + u1fn w_oth := by dsimp only [w_oth, W, u1fn]; split_ifs <;> assumption
      let P3' := P3_nt.erase w
      have hP3_ms : (P3' : Multiset _) + ({w} : Multiset _) = (P3_nt : Multiset _) := by
        dsimp only [P3']; rw [← Multiset.coe_erase, add_comm, Multiset.singleton_add]
        exact Multiset.cons_erase (Multiset.mem_coe.mpr hw_in)
      have hP3'_len : P3'.length + 1 = P3_nt.length := by have := congrArg Multiset.card hP3_ms; simp at this; exact this
      have hwo_in' : w_oth ∈ P3' := by
        have hm : w_oth ∈ (P3' : Multiset _) + ({w} : Multiset _) := by rw [hP3_ms]; exact Multiset.mem_coe.mpr hwo_in
        rcases Multiset.mem_add.mp hm with h | h; exact Multiset.mem_coe.mp h; simp [Ne.symm hw_ne] at h
      have hP3'_sum : (P3'.map cost).sum + cost w = (P3_nt.map cost).sum := by
        have h := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP3_ms
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
          Multiset.map_coe, Multiset.sum_coe] at h; exact h
      have hP3'_wu : (P3'.map W).sum + (P3'.map u1fn).sum + (W w + u1fn w) = (P3_nt.map W).sum + (P3_nt.map u1fn).sum := by
        have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hP3_ms
        have h2 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map u1fn).sum) hP3_ms
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
          Multiset.map_coe, Multiset.sum_coe] at h1 h2; clear * - h1 h2; omega
      have hP3'_wu_pos : 1 ≤ (P3'.map W).sum + (P3'.map u1fn).sum := by
        have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hwo_in')
        have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hwo_in'); omega
      by_cases hmv : (P1_nt.map cost).sum + cost w ≤ (t - M) + p - 1
      · have h1_wu : 1 ≤ ((w :: P1_nt).map W).sum + ((w :: P1_nt).map u1fn).sum := by
          simp only [List.map_cons, List.sum_cons]; clear * - hwu_w; omega
        have h1_sum : ((w :: P1_nt).map cost).sum ≤ (t - M) + p - 1 := by
          simp only [List.map_cons, List.sum_cons]; clear * - hmv; omega
        have h3_sum : (P3'.map cost).sum ≤ (t - M) + q - 1 := by clear * - hP3'_sum hP3_sum'; omega
        have h1_len : (w :: P1_nt).length ≤ p - 1 := by simp only [List.length_cons]; clear * - hhi1_pos; omega
        have h3_len : P3'.length ≤ q - 1 := by clear * - hP3'_len hP3_len; omega
        have hok := hwu_both_ok (w :: P1_nt) P3' h1_wu hP3'_wu_pos h1_sum h3_sum h1_len h3_len
        exact s5_dm2_apply_part hM3 hp2 hq3 hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
          js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
          (w :: P1_nt) P3' cl
          (by rw [← hpart, ← hP3_ms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
          hcl_z h1_len h3_len h1_sum h3_sum
          (by simp only [hflat_flt, hu0z]; exact hok) hd
      · have hhi2_ge : D w + W w ≤ q - 1 - P3_nt.length := by
          have hrem_lb : cost w_oth + 2 * (P3'.length - 1) ≤ (P3'.map cost).sum := by
            have h1 := Multiset.cons_erase (Multiset.mem_coe.mpr hwo_in')
            have h2 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) h1
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h2
            have h3 : 2 * ((P3' : Multiset _).erase w_oth).card ≤ (((P3' : Multiset _).erase w_oth).map cost).sum := by
              have hle : ∀ m : Multiset (Fin (M - 1)), (∀ u ∈ m, 2 ≤ cost u) → 2 * m.card ≤ (m.map cost).sum := by
                intro m; refine Multiset.induction_on m (by simp) (fun a s ih ha => ?_)
                simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
                have := ha a (by simp); have := ih (fun x hx => ha x (Multiset.mem_cons_of_mem hx)); omega
              exact hle _ (fun u hu => by
                have hm : u ∈ P3_nt := Multiset.mem_coe.mp (by rw [← hP3_ms]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase hu)))
                have := hnt_ge2 u (by simp [hm]); dsimp only [cost, D, W]; omega)
            have hc := congrArg Multiset.card h1
            simp only [Multiset.card_cons, Multiset.coe_card] at hc
            clear * - h2 h3 hc; omega
          have hP3'_pos : 1 ≤ P3'.length := List.length_pos_of_mem hwo_in'
          clear * - hmv hsum_all hP3'_sum hrem_lb hw_le hP3'_len hP3'_pos hP3_len hp2 hq3 hMt1; dsimp only [cost] at *; omega
        have hhi2_ge1 : 1 ≤ q - 1 - P3_nt.length := by have := hu_sp w; clear * - hhi2_ge hwu_w this; omega
        have hhi1_odd : (p - 1 - P1_nt.length) % 2 = 1 := by
          by_contra hev
          have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
          apply hok0; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
          · clear * - hev; omega
          · clear * - hwu3_ge2 hP3_sum' hP3_len hhc3 hq3; omega
        by_cases hcl_ne : cl ≠ []
        · cases hcl_eq : cl with
          | nil => exact (hcl_ne hcl_eq).elim
          | cons c0 cl' =>
            have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
            have hE3a : (t - M) + (p - 1 - P1_nt.length) = 2 * (P1_nt.map kfn).sum ∧ (t - M) % 2 = 1 := by
              by_contra hnot
              have hcl1 : 1 ≤ cl.length := by simp [hcl_eq]
              apply hok0; refine ⟨by omega, by omega, by omega, by omega, hnot, ?_⟩
              clear * - hwu3_ge2 hP3_sum' hP3_len hhc3 hq3; omega
            have hc0_z := hcl_z c0 (by simp [hcl_eq])
            exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00_ok b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
              js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
              P1_nt P3_nt cl' c0 2 (Or.inr rfl)
              (by rw [← hpart, hcl_eq]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
              (fun u hu => hcl_z u (by simp [hcl_eq, hu]))
              (by simp; omega) (by simp; clear * - hhi2_ge1 hq3 hc0_z; omega)
              (by have hDWc : (b_cur[c0.val + 1]'(s5_lt_succ_len hblen c0.isLt)).dF + (c_in[c0.val + 1]'(s5_lt_succ_len hclen c0.isLt)).dF +
                    (eb_int[c0.val]'(hebl.symm ▸ c0.isLt) + ec_int[c0.val]'(hecl.symm ▸ c0.isLt)) = 0 := hc0_z
                  have hcll : cl.length = cl'.length + 1 := by simp [hcl_eq]
                  simp only [hflat_flt, hu0z, show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte, hDWc]
                  exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                    (W0 := eb0 + ec0) (W1 := (P1_nt.map W).sum) (W3 := (P3_nt.map W).sum)
                    (u0 := 0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                    (by clear * - hsum_all hhc1 hhc3 hW0_eq0 hcll hP1_len hP3_len hhi1_pos hhi2_ge1 hp2 hq3 hMt1; omega)
                    (Or.inl ⟨by clear * - hE3a hhi1_pos hp2 hMt1; omega,
                      by clear * - hE3a hMt1; omega, by clear * - hE3a hhi1_pos hp2; omega, hwu1_z,
                      by clear * - hwu3_ge2; omega⟩)) hd
        · have hcl_nil : cl = [] := Classical.not_not.mp hcl_ne
          have hhc1 := hcost_e P1_nt; have hhc3' := hcost_e P3'
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00_ok b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1_nt P3' [] w 2 (Or.inr rfl)
            (by rw [← hpart, hcl_nil, ← hP3_ms]; simp only [Multiset.coe_nil, add_zero]; abel)
            (fun _ h => (List.not_mem_nil h).elim)
            (by simp; omega) (by simp; dsimp only [D, W] at hhi2_ge; clear * - hhi2_ge hP3'_len hP3_len hq3; omega)
            (by have hcl0 : cl.length = 0 := by simp [hcl_nil]
                have hcw : cost w = 1 + (D w + W w) := by dsimp only [cost]; omega
                simp only [hflat_flt, hu0z, List.length_nil, show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3'.map kfn).sum)
                  (W0 := eb0 + ec0) (W1 := (P1_nt.map W).sum) (W3 := (P3'.map W).sum)
                  (u0 := 0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3'.map u1fn).sum)
                  (by dsimp only [D, W] at hcw hhi2_ge; clear * - hsum_all hP3'_sum hcw hhc1 hhc3' hW0_eq0 hcl0 hP1_len hP3'_len hP3_len hhi1_pos hhi2_ge hp2 hq3 hMt1; omega)
                  (Or.inr (Or.inr (Or.inl ⟨rfl, by clear * - hW0_eq0; omega,
                    by clear * - hhi1_odd hhi1_pos hp2; omega, hwu1_z,
                    by clear * - hP1_sum' hhc1 hwu1_z hP1_len hhi1_pos hp2 hMt1; omega,
                    by dsimp only [D, W] at hcw hhi2_ge; clear * - hP3_sum' hP3'_sum hcw hhc3' hP3'_len hP3_len hhi2_ge hq3 hMt1; omega,
                    by clear * - hP3'_wu_pos; omega⟩)))) hd
    · have hwu1_ge2 : 2 ≤ (P1_nt.map W).sum + (P1_nt.map u1fn).sum := by
        have hle : (x1 ::ₘ {x2} : Multiset (Fin (M - 1))) ≤ (P1_nt : Multiset (Fin (M - 1))) := by
          rw [Multiset.le_iff_count]; intro u
          by_cases h1 : u = x1
          · subst h1; simp [hxne]; exact hx1
          · by_cases h2 : u = x2
            · subst h2; simp [Ne.symm hxne]; exact hx2
            · simp [h1, h2]
        rcases Multiset.le_iff_exists_add.mp (Multiset.map_le_map (f := fun u => W u + u1fn u) hle) with ⟨rem, hrem⟩
        have hs := congrArg Multiset.sum hrem
        have hadd : ∀ l : List (Fin (M - 1)), (l.map (fun u => W u + u1fn u)).sum = (l.map W).sum + (l.map u1fn).sum := by
          intro l; induction l with | nil => simp | cons a r ih => simp [ih]; omega
        simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_cons,
          Multiset.sum_singleton, Multiset.map_coe, Multiset.sum_coe] at hs
        rw [hadd] at hs
        have h1' : 1 ≤ W x1 + u1fn x1 := hwu1
        have h2' : 1 ≤ W x2 + u1fn x2 := hwu2
        clear * - h1' h2' hs; omega
      have hwu3_z : (P3_nt.map W).sum + (P3_nt.map u1fn).sum = 0 := by
        by_contra hpos
        exact hok0 (hwu_both_ok P1_nt P3_nt (by omega) (by omega) hP1_sum hP3_sum hP1_len hP3_len)
      have hhi2_pos : 1 ≤ q - 1 - P3_nt.length := by
        by_contra h0
        have heq0 : q - 1 - P3_nt.length = 0 := by omega
        have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
        have hP1_sum' : (P1_nt.map cost).sum ≤ (t - M) + p - 1 := hP1_sum
        apply hok0; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
        · clear * - hwu1_ge2 hP1_sum' hP1_len hhc1 hp2; omega
        · clear * - heq0; omega
      let w := if cost x1 ≤ cost x2 then x1 else x2
      let w_oth := if cost x1 ≤ cost x2 then x2 else x1
      have hw_in : w ∈ P1_nt := by dsimp only [w]; split_ifs <;> assumption
      have hwo_in : w_oth ∈ P1_nt := by dsimp only [w_oth]; split_ifs <;> assumption
      have hw_ne : w ≠ w_oth := by dsimp only [w, w_oth]; split_ifs <;> [exact hxne; exact hxne.symm]
      have hw_le : cost w ≤ cost w_oth := by dsimp only [w, w_oth]; split_ifs <;> omega
      have hwu_w : 1 ≤ W w + u1fn w := by dsimp only [w, W, u1fn]; split_ifs <;> assumption
      have hwu_wo : 1 ≤ W w_oth + u1fn w_oth := by dsimp only [w_oth, W, u1fn]; split_ifs <;> assumption
      let P1' := P1_nt.erase w
      have hP1_ms : (P1' : Multiset _) + ({w} : Multiset _) = (P1_nt : Multiset _) := by
        dsimp only [P1']; rw [← Multiset.coe_erase, add_comm, Multiset.singleton_add]
        exact Multiset.cons_erase (Multiset.mem_coe.mpr hw_in)
      have hP1'_len : P1'.length + 1 = P1_nt.length := by have := congrArg Multiset.card hP1_ms; simp at this; exact this
      have hwo_in' : w_oth ∈ P1' := by
        have hm : w_oth ∈ (P1' : Multiset _) + ({w} : Multiset _) := by rw [hP1_ms]; exact Multiset.mem_coe.mpr hwo_in
        rcases Multiset.mem_add.mp hm with h | h; exact Multiset.mem_coe.mp h; simp [Ne.symm hw_ne] at h
      have hP1'_sum : (P1'.map cost).sum + cost w = (P1_nt.map cost).sum := by
        have h := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) hP1_ms
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
          Multiset.map_coe, Multiset.sum_coe] at h; exact h
      have hP1'_wu : (P1'.map W).sum + (P1'.map u1fn).sum + (W w + u1fn w) = (P1_nt.map W).sum + (P1_nt.map u1fn).sum := by
        have h1 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map W).sum) hP1_ms
        have h2 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map u1fn).sum) hP1_ms
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton,
          Multiset.map_coe, Multiset.sum_coe] at h1 h2; clear * - h1 h2; omega
      have hP1'_wu_pos : 1 ≤ (P1'.map W).sum + (P1'.map u1fn).sum := by
        have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hwo_in')
        have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hwo_in'); omega
      by_cases hmv : (P3_nt.map cost).sum + cost w ≤ (t - M) + q - 1
      · have h3_wu : 1 ≤ ((w :: P3_nt).map W).sum + ((w :: P3_nt).map u1fn).sum := by
          simp only [List.map_cons, List.sum_cons]; clear * - hwu_w; omega
        have h1_sum : (P1'.map cost).sum ≤ (t - M) + p - 1 := by clear * - hP1'_sum hP1_sum'; omega
        have h3_sum : ((w :: P3_nt).map cost).sum ≤ (t - M) + q - 1 := by
          simp only [List.map_cons, List.sum_cons]; clear * - hmv; omega
        have h1_len : P1'.length ≤ p - 1 := by clear * - hP1'_len hP1_len; omega
        have h3_len : (w :: P3_nt).length ≤ q - 1 := by simp only [List.length_cons]; clear * - hhi2_pos; omega
        have hok := hwu_both_ok P1' (w :: P3_nt) hP1'_wu_pos h3_wu h1_sum h3_sum h1_len h3_len
        exact s5_dm2_apply_part hM3 hp2 hq3 hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
          js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
          P1' (w :: P3_nt) cl
          (by rw [← hpart, ← hP1_ms]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
          hcl_z h1_len h3_len h1_sum h3_sum
          (by simp only [hflat_flt, hu0z]; exact hok) hd
      · have hhi1_ge : D w + W w ≤ p - 1 - P1_nt.length := by
          have hrem_lb : cost w_oth + 2 * (P1'.length - 1) ≤ (P1'.map cost).sum := by
            have h1 := Multiset.cons_erase (Multiset.mem_coe.mpr hwo_in')
            have h2 := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map cost).sum) h1
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h2
            have h3 : 2 * ((P1' : Multiset _).erase w_oth).card ≤ (((P1' : Multiset _).erase w_oth).map cost).sum := by
              have hle : ∀ m : Multiset (Fin (M - 1)), (∀ u ∈ m, 2 ≤ cost u) → 2 * m.card ≤ (m.map cost).sum := by
                intro m; refine Multiset.induction_on m (by simp) (fun a s ih ha => ?_)
                simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
                have := ha a (by simp); have := ih (fun x hx => ha x (Multiset.mem_cons_of_mem hx)); omega
              exact hle _ (fun u hu => by
                have hm : u ∈ P1_nt := Multiset.mem_coe.mp (by rw [← hP1_ms]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_of_mem_erase hu)))
                have := hnt_ge2 u (by simp [hm]); dsimp only [cost, D, W]; omega)
            have hc := congrArg Multiset.card h1
            simp only [Multiset.card_cons, Multiset.coe_card] at hc
            clear * - h2 h3 hc; omega
          have hP1'_pos : 1 ≤ P1'.length := List.length_pos_of_mem hwo_in'
          clear * - hmv hsum_all hP1'_sum hrem_lb hw_le hP1'_len hP1'_pos hP1_len hp2 hq3 hMt1; dsimp only [cost] at *; omega
        have hhi1_ge1 : 1 ≤ p - 1 - P1_nt.length := by have := hu_sp w; clear * - hhi1_ge hwu_w this; omega
        have hhi2_odd : (q - 1 - P3_nt.length) % 2 = 1 := by
          by_contra hev
          have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
          apply hok0; refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
          · clear * - hwu1_ge2 hP1_sum' hP1_len hhc1 hp2; omega
          · clear * - hev; omega
        by_cases hcl_ne : cl ≠ []
        · cases hcl_eq : cl with
          | nil => exact (hcl_ne hcl_eq).elim
          | cons c0 cl' =>
            have hhc1 := hcost_e P1_nt; have hhc3 := hcost_e P3_nt
            have hE3b : (t - M) + (q - 1 - P3_nt.length) = 2 * (P3_nt.map kfn).sum ∧ (t - M) % 2 = 1 := by
              by_contra hnot
              have hcl1 : 1 ≤ cl.length := by simp [hcl_eq]
              apply hok0; refine ⟨by omega, by omega, by omega, by omega, ?_, hnot⟩
              clear * - hwu1_ge2 hP1_sum' hP1_len hhc1 hp2; omega
            have hc0_z := hcl_z c0 (by simp [hcl_eq])
            exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00_ok b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
              js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
              P1_nt P3_nt cl' c0 1 (Or.inl rfl)
              (by rw [← hpart, hcl_eq]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
              (fun u hu => hcl_z u (by simp [hcl_eq, hu]))
              (by simp; clear * - hhi1_ge1 hp2 hc0_z; omega) (by simp; omega)
              (by have hDWc : (b_cur[c0.val + 1]'(s5_lt_succ_len hblen c0.isLt)).dF + (c_in[c0.val + 1]'(s5_lt_succ_len hclen c0.isLt)).dF +
                    (eb_int[c0.val]'(hebl.symm ▸ c0.isLt) + ec_int[c0.val]'(hecl.symm ▸ c0.isLt)) = 0 := hc0_z
                  have hcll : cl.length = cl'.length + 1 := by simp [hcl_eq]
                  simp only [hflat_flt, hu0z, show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte, hDWc]
                  exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                    (W0 := eb0 + ec0) (W1 := (P1_nt.map W).sum) (W3 := (P3_nt.map W).sum)
                    (u0 := 0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                    (by clear * - hsum_all hhc1 hhc3 hW0_eq0 hcll hP1_len hP3_len hhi1_ge1 hhi2_pos hp2 hq3 hMt1; omega)
                    (Or.inr (Or.inl ⟨by clear * - hE3b hhi2_pos hq3 hMt1; omega,
                      by clear * - hE3b hMt1; omega, by clear * - hE3b hhi2_pos hq3; omega, hwu3_z,
                      by clear * - hwu1_ge2; omega⟩))) hd
        · have hcl_nil : cl = [] := Classical.not_not.mp hcl_ne
          have hhc1' := hcost_e P1'; have hhc3 := hcost_e P3_nt
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00_ok b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1' P3_nt [] w 1 (Or.inl rfl)
            (by rw [← hpart, hcl_nil, ← hP1_ms])
            (fun _ h => (List.not_mem_nil h).elim)
            (by simp; dsimp only [D, W] at hhi1_ge; clear * - hhi1_ge hP1'_len hP1_len hp2; omega) (by simp; clear * - hhi2_pos hq3; omega)
            (by have hcl0 : cl.length = 0 := by simp [hcl_nil]
                have hcw : cost w = 1 + (D w + W w) := by dsimp only [cost]; omega
                simp only [hflat_flt, hu0z, List.length_nil, show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1'.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                  (W0 := eb0 + ec0) (W1 := (P1'.map W).sum) (W3 := (P3_nt.map W).sum)
                  (u0 := 0) (u1 := (P1'.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                  (by dsimp only [D, W] at hcw hhi1_ge; clear * - hsum_all hP1'_sum hcw hhc1' hhc3 hW0_eq0 hcl0 hP1'_len hP1_len hP3_len hhi1_ge hhi2_pos hp2 hq3 hMt1; omega)
                  (Or.inr (Or.inr (Or.inr ⟨rfl, by clear * - hW0_eq0; omega,
                    by clear * - hhi2_odd hhi2_pos hq3; omega, hwu3_z,
                    by clear * - hP3_sum' hhc3 hwu3_z hP3_len hhi2_pos hq3 hMt1; omega,
                    by dsimp only [D, W] at hcw hhi1_ge; clear * - hP1_sum' hP1'_sum hcw hhc1' hP1'_len hP1_len hhi1_ge hp2 hMt1; omega,
                    by clear * - hP1'_wu_pos; omega⟩)))) hd


private lemma s5_dm2_W0pos_E3b_branch {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (nt P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (D W cost u1fn kfn : Fin (M - 1) → ℕ) (k0 u0 W0 K0 : ℕ)
    (hD_eq : ∀ u : Fin (M - 1), D u = (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)
    (hW_eq : ∀ u : Fin (M - 1), W u = eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))
    (hcost_def : ∀ u : Fin (M - 1), cost u = 1 + D u + W u)
    (hu1_eq : ∀ u : Fin (M - 1), u1fn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hk_eq : ∀ u : Fin (M - 1), kfn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hk0_eq : k0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hu0_eq : u0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hW0_eq : W0 = eb0 + ec0) (hK0_eq : K0 = 2 * k0 + W0 + u0 + cl.length)
    (hcl_z : ∀ u ∈ cl, D u + W u = 0)
    (hnt_ge2 : ∀ u ∈ nt, 1 ≤ D u + W u)
    (_hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hW0u0 : 1 ≤ W0 + u0)
    (hd00_ok : d_00 = 0 ∨ M = 3 ∨
      ∀ u : Fin (M - 1), W u + u1fn u = 0 → 2 * D u ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (hnt_pw' : List.Pairwise (fun a b : Fin (M - 1) => cost a ≥ cost b) nt)
    (hrun' : s5TwoBinRun cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) nt [] [] = some (P1_nt, P3_nt))
    (hflat_flt : ∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
      (((L.map (fun u => (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter p_pred).length =
      (L.map (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter p_pred).length)).sum)
    (hcost_e' : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum)
    (hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1)
    (hW_tot' : W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁)
    (hsum_all' : (P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M))
    (_hP1_s : (P1_nt.map cost).sum ≤ (t - M) + p - 1)
    (hP3_s : (P3_nt.map cost).sum ≤ (t - M) + q - 1)
    (hE3b' : (t - M) + (q - 1 - P3_nt.length) = 2 * (P3_nt.map kfn).sum ∧ (t - M) % 2 = 1)
    (happly_noE3 : ∀ (Q1 Q3 : List (Fin (M - 1))),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) →
      Q1.length ≤ p - 1 → Q3.length ≤ q - 1 →
      (Q1.map cost).sum ≤ (t - M) + p - 1 → (Q3.map cost).sum ≤ (t - M) + q - 1 →
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) →
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) →
      S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item)) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hhc1 := hcost_e' P1_nt; have hhc3 := hcost_e' P3_nt
  have hP3_eq : (P3_nt.map cost).sum = (t - M) + q - 1 ∧ (P3_nt.map W).sum = 0 ∧ (P3_nt.map u1fn).sum = 0 := by
    clear * - hE3b' hhc3 hP3_s hP3_len hq3; omega
  have hP1_eq : (P1_nt.map cost).sum + K0 = p - 1 := by clear * - hP3_eq hsum_all' hp2 hq3 hMt1; omega
  have hP3_ne : 1 ≤ P3_nt.length := by
    by_contra h0; have hnil : P3_nt = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hE3b'; simp at hE3b'; clear * - hE3b' hMt1; omega
  have hP1_2l : 2 * P1_nt.length ≤ (P1_nt.map cost).sum := by
    have h1 := list_length_mul_le_sum (L := P1_nt.map cost) (a := 2) (fun c hc => by
      rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
      have := hnt_ge2 u (Multiset.mem_coe.mp (by rw [← hnt_ms]; simp [hu]))
      rw [hcost_def u]; omega)
    simp at h1; omega
  by_cases hP3_ge2 : 2 ≤ P3_nt.length
  · have hnd_all : (P1_nt ++ P3_nt ++ cl).Nodup :=
      (Multiset.coe_eq_coe.mp (by simpa [Multiset.coe_add] using hpart)).nodup_iff.mpr (List.nodup_finRange _)
    have hnd_nt : nt.Nodup := Multiset.coe_nodup.mp (by
      rw [← hnt_ms]; simpa [Multiset.coe_add] using Multiset.coe_nodup.mpr (List.nodup_append.mp hnd_all).1)
    have hnd3 : P3_nt.Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd_all).1).2.1
    rcases s5_dm2_W0pos_E3b_ge2 hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1
        (by clear * - hK0_eq hW0u0; omega) (fun h => by clear * - hK0_eq h; omega)
        cost kfn W u1fn nt P1_nt P3_nt hcost_e' hnt_pw' hnd_nt hnd3
        (fun u hu => by have := hnt_ge2 u hu; rw [hcost_def u]; omega)
        hnt_ms hpart_len hW_tot' hsum_all' hP3_len hP3_s hrun' hP3_eq hP1_eq hP1_2l hP3_ge2 with
      ⟨Q1', Q3', hms', hl1', hl3', hs1', hs3', hne1', hne3'⟩
    exact happly_noE3 Q1' Q3' hms' hl1' hl3' hs1' hs3' hne1' hne3'
  · have hP3_1 : P3_nt.length = 1 := by omega
    rcases List.length_eq_one_iff.mp hP3_1 with ⟨y, hP3_eq_y⟩
    have hmap_k : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
          (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum = (L.map kfn).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hk_eq u).symm))
    have hmap_u1 : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
          (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)).sum = (L.map u1fn).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hu1_eq u).symm))
    have hmap_W : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = (L.map W).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hW_eq u).symm))
    by_cases h00 : d_00 = 0 ∨ M = 3
    · by_cases hcl_ne : cl ≠ []
      · cases hcl_eq : cl with
        | nil => exact (hcl_ne hcl_eq).elim
        | cons c0 cl' =>
          have hc0_z : D c0 + W c0 = 0 := hcl_z c0 (by simp [hcl_eq])
          have hhi2_pos : 1 ≤ q - 1 - P3_nt.length := by clear * - hE3b' hhc3; omega
          have hhi1_pos : 1 ≤ p - 1 - P1_nt.length := by
            have hcl1 : 1 ≤ cl.length := by simp [hcl_eq]
            clear * - hP1_2l hP1_eq hK0_eq hW0u0 hcl1 hp2; omega
          have hDWc : (b_cur[c0.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub c0.isLt)).dF +
              (c_in[c0.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub c0.isLt)).dF +
              (eb_int[c0.val]'(hebl.symm ▸ c0.isLt) + ec_int[c0.val]'(hecl.symm ▸ c0.isLt)) = 0 := by
            rw [← hD_eq c0, ← hW_eq c0]; exact hc0_z
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1_nt P3_nt cl' c0 1 (Or.inl rfl)
            (by rw [← hpart, hcl_eq]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
            (fun u hu => by rw [← hD_eq u, ← hW_eq u]; exact hcl_z u (by simp [hcl_eq, hu]))
            (by simp only [↓reduceIte, hDWc]; clear * - hhi1_pos hp2; omega)
            (by simp only [show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte]; clear * - hhi2_pos hq3; omega)
            (by have hcll : cl.length = cl'.length + 1 := by simp [hcl_eq]
                simp only [hflat_flt, show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte, hDWc]
                rw [hmap_k P1_nt, hmap_k P3_nt, hmap_u1 P1_nt, hmap_u1 P3_nt, hmap_W P1_nt, hmap_W P3_nt, ← hk0_eq, ← hu0_eq, ← hW0_eq]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                  (W0 := W0) (W1 := (P1_nt.map W).sum) (W3 := (P3_nt.map W).sum)
                  (u0 := u0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                  (by clear * - hsum_all' hK0_eq hhc1 hhc3 hcll _hP1_len hP3_len hhi1_pos hhi2_pos hp2 hq3 hMt1; omega)
                  (Or.inr (Or.inl ⟨by clear * - hE3b' hhi2_pos hq3 hMt1; omega,
                    by clear * - hE3b' hMt1; omega, by clear * - hE3b' hhi2_pos hq3; omega,
                    by clear * - hP3_eq; omega, by clear * - hW0u0; omega⟩))) hd
      · have hcl_nil : cl = [] := Classical.not_not.mp hcl_ne
        have hP1_ne : P1_nt ≠ [] := by intro h; rw [h, hcl_nil, hP3_eq_y] at hpart_len; simp at hpart_len; omega
        cases hP1_eq_c : P1_nt with
        | nil => exact (hP1_ne hP1_eq_c).elim
        | cons w P1' =>
          have hhi2_pos : 1 ≤ q - 1 - P3_nt.length := by clear * - hE3b' hhc3; omega
          have hP1'_hi : P1'.length + 2 + (D w + W w) ≤ p := by
            have h1 := list_length_mul_le_sum (L := P1'.map cost) (a := 2) (fun c hc => by
              rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
              have := hnt_ge2 u (Multiset.mem_coe.mp (by rw [← hnt_ms, hP1_eq_c]; simp [hu]))
              rw [hcost_def u]; omega)
            rw [hP1_eq_c] at hP1_eq; simp at hP1_eq h1
            have hcw := hcost_def w
            clear * - hP1_eq hK0_eq h1 hcw hW0u0 hp2; omega
          have hhc1' := hcost_e' P1'
          have hDWw : (b_cur[w.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub w.isLt)).dF +
              (c_in[w.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub w.isLt)).dF +
              (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) = D w + W w := by
            rw [hD_eq w, hW_eq w]
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1' P3_nt [] w 1 (Or.inl rfl)
            (by rw [← hpart, hcl_nil, hP1_eq_c]; simp only [Multiset.coe_nil, add_zero, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
            (fun _ h => (List.not_mem_nil h).elim)
            (by simp only [↓reduceIte, hDWw]; exact hP1'_hi)
            (by simp only [show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte]; clear * - hhi2_pos hq3; omega)
            (by have hcl0 : cl.length = 0 := by simp [hcl_nil]
                have hcw := hcost_def w
                rw [hP1_eq_c] at hsum_all' hP1_eq _hP1_s _hP1_len hhc1
                simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum_all' hP1_eq _hP1_s _hP1_len hhc1
                simp only [hflat_flt, List.length_nil, show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte, hDWw]
                rw [hmap_k P1', hmap_k P3_nt, hmap_u1 P1', hmap_u1 P3_nt, hmap_W P1', hmap_W P3_nt, ← hk0_eq, ← hu0_eq, ← hW0_eq]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1'.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                  (W0 := W0) (W1 := (P1'.map W).sum) (W3 := (P3_nt.map W).sum)
                  (u0 := u0) (u1 := (P1'.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                  (by clear * - hsum_all' hK0_eq hcw hhc1' hhc3 hcl0 _hP1_len hP3_len hP1'_hi hhi2_pos hp2 hq3 hMt1; omega)
                  (Or.inr (Or.inl ⟨by clear * - hE3b' hhi2_pos hq3 hMt1; omega,
                    by clear * - hE3b' hMt1; omega, by clear * - hE3b' hhi2_pos hq3; omega,
                    by clear * - hP3_eq; omega, by clear * - hW0u0; omega⟩))) hd
    · exfalso
      have hm3 := (hd00_ok.resolve_left (fun h => h00 (Or.inl h))).resolve_left (fun h => h00 (Or.inr h))
      have hwyz : W y + u1fn y = 0 := by rw [hP3_eq_y] at hP3_eq; simp at hP3_eq; omega
      have hm3y := hm3 y hwyz
      have hDy_eq : D y = (t - M) + q - 2 := by
        have hcy := hcost_def y
        rw [hP3_eq_y] at hP3_eq; simp at hP3_eq; clear * - hP3_eq hcy hwyz hq3 hMt1; omega
      have hhi2_odd : (q - 2) % 2 = 1 := by rw [hP3_eq_y] at hE3b'; simp at hE3b'; omega
      have hM4 : 4 ≤ M := by have : M ≠ 3 := fun h => h00 (Or.inr h); omega
      clear * - hm3y hDy_eq hsum_f hpq hqt hq3 hp2 hb1 hc1 hhi2_odd hMt1 hM4; omega


private lemma s5_dm2_W0pos_E3a_branch {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (nt P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (D W cost u1fn kfn : Fin (M - 1) → ℕ) (k0 u0 W0 K0 : ℕ)
    (hD_eq : ∀ u : Fin (M - 1), D u = (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)
    (hW_eq : ∀ u : Fin (M - 1), W u = eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))
    (hcost_def : ∀ u : Fin (M - 1), cost u = 1 + D u + W u)
    (hu1_eq : ∀ u : Fin (M - 1), u1fn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hk_eq : ∀ u : Fin (M - 1), kfn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hk0_eq : k0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hu0_eq : u0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hW0_eq : W0 = eb0 + ec0) (hK0_eq : K0 = 2 * k0 + W0 + u0 + cl.length)
    (hcl_z : ∀ u ∈ cl, D u + W u = 0)
    (hnt_ge2 : ∀ u ∈ nt, 1 ≤ D u + W u)
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hW0u0 : 1 ≤ W0 + u0)
    (hd00_ok : d_00 = 0 ∨ M = 3 ∨
      ∀ u : Fin (M - 1), W u + u1fn u = 0 → 2 * D u ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (hnt_pw' : List.Pairwise (fun a b : Fin (M - 1) => cost a ≥ cost b) nt)
    (hrun' : s5TwoBinRun cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) nt [] [] = some (P1_nt, P3_nt))
    (hflat_flt : ∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
      (((L.map (fun u => (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops)).flatten).filter p_pred).length =
      (L.map (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter p_pred).length)).sum)
    (hcost_e' : ∀ L : List (Fin (M - 1)), (L.map cost).sum = L.length + 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum)
    (hpart_len : P1_nt.length + P3_nt.length + cl.length = M - 1)
    (hW_tot' : W0 + (P1_nt.map W).sum + (P3_nt.map W).sum = b₁ + c₁)
    (hsum_all' : (P1_nt.map cost).sum + (P3_nt.map cost).sum + K0 = (p - 1) + (q - 1) + (t - M))
    (hP1_s : (P1_nt.map cost).sum ≤ (t - M) + p - 1)
    (_hP3_s : (P3_nt.map cost).sum ≤ (t - M) + q - 1)
    (hE3a' : (t - M) + (p - 1 - P1_nt.length) = 2 * (P1_nt.map kfn).sum ∧ (t - M) % 2 = 1)
    (happly_noE3 : ∀ (Q1 Q3 : List (Fin (M - 1))),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) →
      Q1.length ≤ p - 1 → Q3.length ≤ q - 1 →
      (Q1.map cost).sum ≤ (t - M) + p - 1 → (Q3.map cost).sum ≤ (t - M) + q - 1 →
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) →
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) →
      S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item)) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hhc1 := hcost_e' P1_nt; have hhc3 := hcost_e' P3_nt
  have hP1_eq : (P1_nt.map cost).sum = (t - M) + p - 1 ∧ (P1_nt.map W).sum = 0 ∧ (P1_nt.map u1fn).sum = 0 := by
    clear * - hE3a' hhc1 hP1_s hP1_len hp2; omega
  have hP3_eq : (P3_nt.map cost).sum + K0 = q - 1 := by clear * - hP1_eq hsum_all' hp2 hq3 hMt1; omega
  have hP1_ne : 1 ≤ P1_nt.length := by
    by_contra h0; have hnil : P1_nt = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hE3a'; simp at hE3a'; clear * - hE3a' hMt1; omega
  have hP3_2l : 2 * P3_nt.length ≤ (P3_nt.map cost).sum := by
    have h1 := list_length_mul_le_sum (L := P3_nt.map cost) (a := 2) (fun c hc => by
      rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
      have := hnt_ge2 u (Multiset.mem_coe.mp (by rw [← hnt_ms]; simp [hu]))
      rw [hcost_def u]; omega)
    simp at h1; omega
  by_cases hP1_ge2 : 2 ≤ P1_nt.length
  · rcases s5_dm2_W0pos_E3a_ge2 hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1
        (by clear * - hK0_eq hW0u0; omega) (fun h => by clear * - hK0_eq h; omega)
        cost kfn W u1fn nt P1_nt P3_nt hcost_e' hnt_pw'
        (fun u hu => by have := hnt_ge2 u hu; rw [hcost_def u]; omega)
        hnt_ms hpart_len hW_tot' hsum_all' hP1_len hP1_s hrun' hP1_eq hP3_eq hP3_2l hP1_ge2 with
      ⟨Q1', Q3', hms', hl1', hl3', hs1', hs3', hne1', hne3'⟩
    exact happly_noE3 Q1' Q3' hms' hl1' hl3' hs1' hs3' hne1' hne3'
  · have hP1_1 : P1_nt.length = 1 := by omega
    rcases List.length_eq_one_iff.mp hP1_1 with ⟨x, hP1_eq_x⟩
    have hmap_k : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
          (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum = (L.map kfn).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hk_eq u).symm))
    have hmap_u1 : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
          (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)).sum = (L.map u1fn).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hu1_eq u).symm))
    have hmap_W : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
        eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = (L.map W).sum :=
      fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hW_eq u).symm))
    by_cases h00 : d_00 = 0 ∨ M = 3
    · by_cases hcl_ne : cl ≠ []
      · cases hcl_eq : cl with
        | nil => exact (hcl_ne hcl_eq).elim
        | cons c0 cl' =>
          have hc0_z : D c0 + W c0 = 0 := hcl_z c0 (by simp [hcl_eq])
          have hhi1_pos : 1 ≤ p - 1 - P1_nt.length := by clear * - hE3a' hhc1; omega
          have hhi2_pos : 1 ≤ q - 1 - P3_nt.length := by
            have hcl1 : 1 ≤ cl.length := by simp [hcl_eq]
            clear * - hP3_2l hP3_eq hK0_eq hW0u0 hcl1 hq3; omega
          have hDWc : (b_cur[c0.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub c0.isLt)).dF +
              (c_in[c0.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub c0.isLt)).dF +
              (eb_int[c0.val]'(hebl.symm ▸ c0.isLt) + ec_int[c0.val]'(hecl.symm ▸ c0.isLt)) = 0 := by
            rw [← hD_eq c0, ← hW_eq c0]; exact hc0_z
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1_nt P3_nt cl' c0 2 (Or.inr rfl)
            (by rw [← hpart, hcl_eq]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
            (fun u hu => by rw [← hD_eq u, ← hW_eq u]; exact hcl_z u (by simp [hcl_eq, hu]))
            (by simp only [show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte]; clear * - hhi1_pos hp2; omega)
            (by simp only [↓reduceIte, hDWc]; clear * - hhi2_pos hq3; omega)
            (by have hcll : cl.length = cl'.length + 1 := by simp [hcl_eq]
                simp only [hflat_flt, show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte, hDWc]
                rw [hmap_k P1_nt, hmap_k P3_nt, hmap_u1 P1_nt, hmap_u1 P3_nt, hmap_W P1_nt, hmap_W P3_nt, ← hk0_eq, ← hu0_eq, ← hW0_eq]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3_nt.map kfn).sum)
                  (W0 := W0) (W1 := (P1_nt.map W).sum) (W3 := (P3_nt.map W).sum)
                  (u0 := u0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3_nt.map u1fn).sum)
                  (by clear * - hsum_all' hK0_eq hhc1 hhc3 hcll hP1_len hP3_len hhi1_pos hhi2_pos hp2 hq3 hMt1; omega)
                  (Or.inl ⟨by clear * - hE3a' hhi1_pos hp2 hMt1; omega,
                    by clear * - hE3a' hMt1; omega, by clear * - hE3a' hhi1_pos hp2; omega,
                    by clear * - hP1_eq; omega, by clear * - hW0u0; omega⟩)) hd
      · have hcl_nil : cl = [] := Classical.not_not.mp hcl_ne
        have hP3_ne : P3_nt ≠ [] := by intro h; rw [h, hcl_nil, hP1_eq_x] at hpart_len; simp at hpart_len; omega
        cases hP3_eq_c : P3_nt with
        | nil => exact (hP3_ne hP3_eq_c).elim
        | cons w P3' =>
          have hhi1_pos : 1 ≤ p - 1 - P1_nt.length := by clear * - hE3a' hhc1; omega
          have hP3'_hi : P3'.length + 2 + (D w + W w) ≤ q := by
            have h1 := list_length_mul_le_sum (L := P3'.map cost) (a := 2) (fun c hc => by
              rcases List.mem_map.mp hc with ⟨u, hu, rfl⟩
              have := hnt_ge2 u (Multiset.mem_coe.mp (by rw [← hnt_ms, hP3_eq_c]; simp [hu]))
              rw [hcost_def u]; omega)
            rw [hP3_eq_c] at hP3_eq; simp at hP3_eq h1
            have hcw := hcost_def w
            clear * - hP3_eq hK0_eq h1 hcw hW0u0 hq3; omega
          have hhc3' := hcost_e' P3'
          have hDWw : (b_cur[w.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub w.isLt)).dF +
              (c_in[w.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub w.isLt)).dF +
              (eb_int[w.val]'(hebl.symm ▸ w.isLt) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) = D w + W w := by
            rw [hD_eq w, hW_eq w]
          exact s5_dm2_apply_l2 hM3 hp2 hq3 hMt1 h00 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
            js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
            P1_nt P3' [] w 2 (Or.inr rfl)
            (by rw [← hpart, hcl_nil, hP3_eq_c]; simp only [Multiset.coe_nil, add_zero, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
            (fun _ h => (List.not_mem_nil h).elim)
            (by simp only [show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte]; clear * - hhi1_pos hp2; omega)
            (by simp only [↓reduceIte, hDWw]; exact hP3'_hi)
            (by have hcl0 : cl.length = 0 := by simp [hcl_nil]
                have hcw := hcost_def w
                rw [hP3_eq_c] at hsum_all' hP3_eq _hP3_s hP3_len hhc3
                simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum_all' hP3_eq _hP3_s hP3_len hhc3
                simp only [hflat_flt, List.length_nil, show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte, hDWw]
                rw [hmap_k P1_nt, hmap_k P3', hmap_u1 P1_nt, hmap_u1 P3', hmap_W P1_nt, hmap_W P3', ← hk0_eq, ← hu0_eq, ← hW0_eq]
                exact s5_dm2_l2_cond_pure (k0 := k0) (k1 := (P1_nt.map kfn).sum) (k3 := (P3'.map kfn).sum)
                  (W0 := W0) (W1 := (P1_nt.map W).sum) (W3 := (P3'.map W).sum)
                  (u0 := u0) (u1 := (P1_nt.map u1fn).sum) (u3 := (P3'.map u1fn).sum)
                  (by clear * - hsum_all' hK0_eq hcw hhc1 hhc3' hcl0 hP1_len hP3_len hhi1_pos hP3'_hi hp2 hq3 hMt1; omega)
                  (Or.inl ⟨by clear * - hE3a' hhi1_pos hp2 hMt1; omega,
                    by clear * - hE3a' hMt1; omega, by clear * - hE3a' hhi1_pos hp2; omega,
                    by clear * - hP1_eq; omega, by clear * - hW0u0; omega⟩)) hd
    · have hm3 := (hd00_ok.resolve_left (fun h => h00 (Or.inl h))).resolve_left (fun h => h00 (Or.inr h))
      have hM4 : 4 ≤ M := by have : M ≠ 3 := fun h => h00 (Or.inr h); omega
      have hP1_eq_x' : cost x = (t - M) + p - 1 ∧ W x = 0 ∧ u1fn x = 0 := by rw [hP1_eq_x] at hP1_eq; simpa using hP1_eq
      have hm3x := hm3 x (by clear * - hP1_eq_x'; omega)
      rcases s5_dm2_W0pos_E3a_d00pos (K0 := K0) (W0 := W0) (cl_len := cl.length) hM4 hp2 hq3 hqt hMt1 hb1 hc1
          (by clear * - hK0_eq hW0u0; omega) (by clear * - hK0_eq; omega)
          cost kfn D W u1fn nt P3_nt x hcost_def hcost_e'
          (fun u hu => by have := hnt_ge2 u hu; rw [hcost_def u]; omega)
          (by rw [← hnt_ms, hP1_eq_x]; simp)
          (by rw [hP1_eq_x] at hpart_len; simpa using hpart_len)
          (by rw [hP1_eq_x] at hW_tot'; simpa using hW_tot')
          hP1_eq_x' hP3_eq hP3_len hP3_2l
          (by rw [hP1_eq_x] at hE3a'; simp only [List.length_singleton, List.map_singleton, List.sum_singleton] at hE3a'
              exact ⟨by clear * - hE3a' hp2; omega, hE3a'.2⟩)
          (by clear * - hm3x hsum_f; omega) with
        ⟨Q1', Q3', hms', hl1', hl3', hs1', hs3', hne1', hne3'⟩
      exact happly_noE3 Q1' Q3' hms' hl1' hl3' hs1' hs3' hne1' hne3'


private lemma s5_dm2_W0pos_E3_dispatch {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (nt P1_nt P3_nt cl : List (Fin (M - 1)))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (D W cost u1fn kfn : Fin (M - 1) → ℕ) (k0 u0 W0 K0 : ℕ)
    (hD_eq : ∀ u : Fin (M - 1), D u = (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)
    (hW_eq : ∀ u : Fin (M - 1), W u = eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))
    (hcost_def : ∀ u : Fin (M - 1), cost u = 1 + D u + W u)
    (hu1_eq : ∀ u : Fin (M - 1), u1fn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hk_eq : ∀ u : Fin (M - 1), kfn u =
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hk0_eq : k0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    (hu0_eq : u0 = (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (hW0_eq : W0 = eb0 + ec0) (hK0_eq : K0 = 2 * k0 + W0 + u0 + cl.length)
    (hcl_z : ∀ u ∈ cl, D u + W u = 0) (hnt_ge2 : ∀ u ∈ nt, 1 ≤ D u + W u)
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hP1_s : (P1_nt.map cost).sum ≤ (t - M) + p - 1) (hP3_s : (P3_nt.map cost).sum ≤ (t - M) + q - 1)
    (hW0u0 : 1 ≤ W0 + u0)
    (hd00_ok : d_00 = 0 ∨ M = 3 ∨
      ∀ u : Fin (M - 1), W u + u1fn u = 0 → 2 * D u ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hnt_pw' : List.Pairwise (fun a b : Fin (M - 1) => cost a ≥ cost b) nt)
    (hrun' : s5TwoBinRun cost (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) nt [] [] = some (P1_nt, P3_nt))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  rcases s5_dm2_W0pos_E3_setup hM3 hp2 hq3 hMt1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
      eb_int ec_int hebl hecl heb_tot hec_tot hsum_f P1_nt P3_nt cl hpart
      D W cost u1fn kfn k0 u0 W0 K0 hD_eq hW_eq hcost_def hu1_eq hk_eq
      hk0_eq hu0_eq hW0_eq hK0_eq hcl_z with ⟨hflat_flt, hcost_e, hpart_len, hW_tot, hsum_all⟩
  have hmap_k : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
      (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)).sum = (L.map kfn).sum :=
    fun L => congrArg List.sum (List.map_congr_left (fun u _ => (hk_eq u).symm))
  have hmap_c : ∀ L : List (Fin (M - 1)), (L.map (fun u : Fin (M - 1) =>
      1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum = (L.map cost).sum :=
    fun L => congrArg List.sum (List.map_congr_left (fun u _ => by rw [hcost_def u, hD_eq u, hW_eq u]))
  have happly_noE3 : ∀ (Q1 Q3 : List (Fin (M - 1))),
      (Q1 : Multiset (Fin (M - 1))) + (Q3 : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) →
      Q1.length ≤ p - 1 → Q3.length ≤ q - 1 →
      (Q1.map cost).sum ≤ (t - M) + p - 1 → (Q3.map cost).sum ≤ (t - M) + q - 1 →
      ¬ ((t - M) + (p - 1 - Q1.length) = 2 * (Q1.map kfn).sum ∧ (t - M) % 2 = 1) →
      ¬ ((t - M) + (q - 1 - Q3.length) = 2 * (Q3.map kfn).sum ∧ (t - M) % 2 = 1) →
      S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
    intro Q1 Q3 hms hl1 hl3 hs1 hs3 hne1 hne3
    exact s5_dm2_apply_part hM3 hp2 hq3 hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
      js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
      Q1 Q3 cl (by rw [hms, ← hnt_ms]; exact hpart) (fun u hu => by rw [← hD_eq u, ← hW_eq u]; exact hcl_z u hu)
      hl1 hl3 (by rw [hmap_c]; exact hs1) (by rw [hmap_c]; exact hs3)
      (by simp only [hflat_flt]; rw [hmap_k Q1, hmap_k Q3, ← hu0_eq]
          exact ⟨by clear * - hW0u0 hW0_eq; omega, by clear * - hW0u0 hW0_eq; omega,
            by clear * - hW0u0 hW0_eq; omega, by clear * - hW0u0 hW0_eq; omega, hne1, hne3⟩) hd
  by_cases hE3a : (t - M) + (p - 1 - P1_nt.length) = 2 * (P1_nt.map kfn).sum ∧ (t - M) % 2 = 1
  · exact s5_dm2_W0pos_E3a_branch hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 b_cur c_in hblen hclen
      hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
      heb_tot hec_tot hjs_ne hsum_f nt P1_nt P3_nt cl hpart hnt_ms
      D W cost u1fn kfn k0 u0 W0 K0 hD_eq hW_eq hcost_def hu1_eq hk_eq
      hk0_eq hu0_eq hW0_eq hK0_eq hcl_z hnt_ge2 hP1_len hP3_len hW0u0 hd00_ok hd
      hnt_pw' hrun' hflat_flt hcost_e hpart_len hW_tot hsum_all hP1_s hP3_s hE3a happly_noE3
  · by_cases hE3b : (t - M) + (q - 1 - P3_nt.length) = 2 * (P3_nt.map kfn).sum ∧ (t - M) % 2 = 1
    · exact s5_dm2_W0pos_E3b_branch hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 b_cur c_in hblen hclen
        hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
        heb_tot hec_tot hjs_ne hsum_f nt P1_nt P3_nt cl hpart hnt_ms
        D W cost u1fn kfn k0 u0 W0 K0 hD_eq hW_eq hcost_def hu1_eq hk_eq
        hk0_eq hu0_eq hW0_eq hK0_eq hcl_z hnt_ge2 hP1_len hP3_len hW0u0 hd00_ok hd
        hnt_pw' hrun' hflat_flt hcost_e hpart_len hW_tot hsum_all hP1_s hP3_s hE3b happly_noE3
    · exact happly_noE3 P1_nt P3_nt hnt_ms hP1_len hP3_len hP1_s hP3_s hE3a hE3b


private lemma s5_dm2_W0pos_E3_repair {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (nt P1_nt P3_nt cl : List (Fin (M - 1)))
    (hnt_pw : List.Pairwise (fun a b : Fin (M - 1) =>
      1 + ((b_cur[a.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub a.isLt)).dF + (c_in[a.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub a.isLt)).dF) +
        (eb_int[a.val]'(hebl.symm ▸ a.isLt) + ec_int[a.val]'(hecl.symm ▸ a.isLt)) ≥
      1 + ((b_cur[b.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub b.isLt)).dF + (c_in[b.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub b.isLt)).dF) +
        (eb_int[b.val]'(hebl.symm ▸ b.isLt) + ec_int[b.val]'(hecl.symm ▸ b.isLt))) nt)
    (hrun : s5TwoBinRun (fun u : Fin (M - 1) =>
      1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))
      (p - 1) ((t - M) + p - 1) (q - 1) ((t - M) + q - 1)
      (fun (Q1 Q3 : List (Fin (M - 1))) (_ : Fin (M - 1)) => decide ((Q1.map (fun u : Fin (M - 1) =>
        1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
          (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤
        (Q3.map (fun u : Fin (M - 1) =>
        1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
          (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum))
      nt [] [] = some (P1_nt, P3_nt))
    (hpart : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) +
      (cl : Multiset (Fin (M - 1))) = (List.finRange (M - 1) : Multiset (Fin (M - 1))))
    (hnt_ms : (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))))
    (hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) = 0)
    (hnt_ge2 : ∀ u ∈ nt, 1 ≤ (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))
    (hP1_len : P1_nt.length ≤ p - 1) (hP3_len : P3_nt.length ≤ q - 1)
    (hP1_sum : (P1_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + p - 1)
    (hP3_sum : (P3_nt.map (fun u : Fin (M - 1) => 1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))).sum ≤ (t - M) + q - 1)
    (hW0pos : 1 ≤ (eb0 + ec0) +
      (((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length)
    (hd00_ok : d_00 = 0 ∨ M = 3 ∨
      ∀ u : Fin (M - 1), (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length = 0 →
        2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) :=
  s5_dm2_W0pos_E3_dispatch hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
    hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
    heb_tot hec_tot hjs_ne hsum_f nt P1_nt P3_nt cl hpart hnt_ms
    (fun u => (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF)
    (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt))
    (fun u => 1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF + (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
      (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)))
    (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (fun u => (((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops ++ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    ((((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length)
    ((((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length)
    (eb0 + ec0)
    (2 * ((((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length) +
      (eb0 + ec0) +
      ((((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops ++ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length) + cl.length)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl rfl rfl rfl hcl_z hnt_ge2 hP1_len hP3_len hP1_sum hP3_sum hW0pos hd00_ok hnt_pw hrun hd


private lemma s5_originA1_Dm2_core {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hW_sep : 1 ≤ (eb0 + ec0) + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∨
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ (eb_int[u1.val]'(by omega) + ec_int[u1.val]'(by omega)) +
          (((b_cur[u1.val + 1]'(by omega)).ops ++ (c_in[u1.val + 1]'(by omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
        1 ≤ (eb_int[u2.val]'(by omega) + ec_int[u2.val]'(by omega)) +
          (((b_cur[u2.val + 1]'(by omega)).ops ++ (c_in[u2.val + 1]'(by omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length)
    (hd00_ok : d_00 = 0 ∨ M = 3 ∨
      (∀ u : Fin (M - 1), (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length = 0 →
        2 * ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁)) ∧
      ((1 ≤ (eb0 + ec0) + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length) ∨
        ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (eb_int[u1.val]'(by omega) + ec_int[u1.val]'(by omega)) +
            (((b_cur[u1.val + 1]'(by omega)).ops ++ (c_in[u1.val + 1]'(by omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
          1 ≤ (eb_int[u2.val]'(by omega) + ec_int[u2.val]'(by omega)) +
            (((b_cur[u2.val + 1]'(by omega)).ops ++ (c_in[u2.val + 1]'(by omega)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
          ∀ v : Fin (M - 1), v ≠ u1 → v ≠ u2 →
            1 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) +
              (eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt)) ≤
              (t - M) + ((b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF) + (eb0 + ec0) + 1))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  let W : Fin (M - 1) → ℕ := fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)
  let D : Fin (M - 1) → ℕ := fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF
  let cost : Fin (M - 1) → ℕ := fun u => 1 + D u + W u
  let u1fn : Fin (M - 1) → ℕ := fun u =>
    (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  let kfn : Fin (M - 1) → ℕ := fun u =>
    (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length
  let D0 := (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF
  let W0 := eb0 + ec0
  let nt_raw := (List.finRange (M - 1)).filter (fun u => decide (0 < D u + W u))
  let cl := (List.finRange (M - 1)).filter (fun u => decide (D u + W u = 0))
  have hpart_raw : (nt_raw : Multiset (Fin (M - 1))) + (cl : Multiset (Fin (M - 1))) =
      (List.finRange (M - 1) : Multiset (Fin (M - 1))) := by
    have h1 := Multiset.filter_add_not (fun u : Fin (M - 1) => 0 < D u + W u) (List.finRange (M - 1) : Multiset _)
    have h2 : (cl : Multiset _) = Multiset.filter (fun u => ¬ 0 < D u + W u) (List.finRange (M - 1) : Multiset _) := by
      rw [Multiset.filter_coe]
      exact congrArg Multiset.ofList (List.filter_congr (fun u _ => by simp only [decide_eq_decide]; omega))
    rw [h2, ← Multiset.filter_coe]; simpa using h1
  let nt := s5SortBy cost nt_raw
  rcases s5SortBy_props cost nt_raw with ⟨hnt_ms_raw, hnt_pw⟩
  have hlen_nt : nt.length + cl.length = M - 1 := by
    have h1 := congrArg Multiset.card hpart_raw; have h2 := congrArg Multiset.card hnt_ms_raw; simp at h1 h2; dsimp only [nt]; omega
  have hnd_nt : nt.Nodup := Multiset.coe_nodup.mp (by
    rw [hnt_ms_raw]
    exact Multiset.coe_nodup.mpr (List.Nodup.filter _ (List.nodup_finRange _)))
  have hcl_z : ∀ u ∈ cl, D u + W u = 0 := fun u hu => by simpa using (List.mem_filter.mp hu).2
  have hnt_ge1 : ∀ u ∈ nt, 1 ≤ D u + W u := fun u hu => by
    have hm : u ∈ nt_raw := Multiset.mem_coe.mp (hnt_ms_raw ▸ Multiset.mem_coe.mpr hu)
    have := (List.mem_filter.mp hm).2; simp at this; omega
  have hnt_sum : (nt.map cost).sum + cl.length + (D0 + 0 + W0) = (p - 1) + (q - 1) + (t - M) := by
    have hsp_b : (b_cur[0]'(s5_lt0_len hblen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF)).sum = s5ItemsDF b_cur :=
      s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
    have hsp_c : (c_in[0]'(s5_lt0_len hclen hM3)).dF + ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF)).sum = s5ItemsDF c_in :=
      s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
    have hW1 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => eb_int[u.val]'(hebl.symm ▸ u.isLt))).sum = eb_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := eb_int)]
      congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
    have hW2 : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ec_int[u.val]'(hecl.symm ▸ u.isLt))).sum = ec_int.sum := by
      conv_rhs => rw [← List.ofFn_getElem (xs := ec_int)]
      congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
    have hadd : ∀ (l : List (Fin (M - 1))) (f g : Fin (M - 1) → ℕ),
        (l.map (fun u => f u + g u)).sum = (l.map f).sum + (l.map g).sum := by
      intro l f g; induction l with | nil => simp | cons a r ih => simp [ih]; omega
    have hce : ∀ l : List (Fin (M - 1)), (l.map cost).sum = l.length + (l.map (fun u => D u + W u)).sum := by
      intro l; induction l with | nil => simp | cons a r ih => simp [cost, ih]; omega
    have hcl_s : (cl.map (fun u => D u + W u)).sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩; exact hcl_z u hu)
    have hp := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map (fun u => D u + W u)).sum) hpart_raw
    have hm := congrArg (fun m : Multiset (Fin (M - 1)) => (m.map (fun u => D u + W u)).sum) hnt_ms_raw
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at hp hm
    rw [hce nt, hm]
    rw [hcl_s, add_zero, hadd (List.finRange (M - 1)) D W,
      hadd (List.finRange (M - 1)) (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF) (fun u => (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF),
      hadd (List.finRange (M - 1)) (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt)) (fun u => ec_int[u.val]'(hecl.symm ▸ u.isLt)),
      hW1, hW2] at hp
    dsimp only [D0, W0]; clear * - hp hsp_b hsp_c heb_tot hec_tot hsum_f hlen_nt hMt1 hp2 hq3 hM3; omega
  by_cases hW0p : 1 ≤ W0 + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  · rcases s5_2bin_greedy (O0 := D0) (u0 := 0) (W0 := W0) (n0 := cl.length) hM3 hp2 hpq hq3 hqt hMt1 hMpq rfl
        cost nt hnt_pw (fun u hu => by have := hnt_ge1 u hu; dsimp only [cost]; omega)
        (fun u _ => hcost_leB u) hlen_nt hnt_sum
        (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) with
      ⟨P1_nt, P3_nt, hPms, hP1l, hP1s, hP3l, hP3s, hrun⟩ | ⟨_, _, _, h0z, _, _⟩
    · exact s5_dm2_W0pos_E3_repair hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all
        h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
        hsum_f nt P1_nt P3_nt cl hnt_pw hrun (by rw [hPms, hnt_ms_raw]; exact hpart_raw) hPms hcl_z hnt_ge1
        hP1l hP3l hP1s hP3s hW0p
        (by rcases hd00_ok with h | h | ⟨h, _⟩; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)) hd
    · exfalso
      have hlen_le_dF : (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤ D0 := by
        have haux : ∀ L : List S5Op, (L.filter (fun op => decide (s5OpDF op = 1))).length ≤ s5OpsDF L := by
          intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
            simp only [List.filter_cons, s5OpsDF]; split_ifs with h1
            · simp at h1; simp; omega
            · omega
        have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
          intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
        simpa [D0, S5Item.dF, happ] using haux ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops)
      clear * - hW0p h0z hlen_le_dF; omega
  · have hW0z : eb0 + ec0 = 0 := by dsimp only [W0] at hW0p; omega
    have hu0z : (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length = 0 := by
      dsimp only [W0] at hW0p; omega
    have hflat_flt : ∀ (p_pred : S5Op → Bool) (L : List (Fin (M - 1))),
        (((L.map (fun u => (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops)).flatten).filter p_pred).length =
        (L.map (fun u => (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter p_pred).length)).sum := by
      intro p_pred L; induction L with | nil => simp | cons a r ih =>
        rw [List.map_cons, List.flatten_cons, List.filter_append, List.length_append, ih, List.map_cons, List.sum_cons]
    have hce : ∀ L : List (Fin (M - 1)), 2 * (L.map kfn).sum + (L.map W).sum + (L.map u1fn).sum + L.length ≤ (L.map cost).sum := by
      intro L; induction L with | nil => simp | cons a r ih =>
        have hle : 2 * kfn a + u1fn a ≤ D a := by
          have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
            clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
          have h1 := (s5_ops_split_le2 ((b_cur[a.val + 1]'(s5_lt_succ_len hblen a.isLt)).ops ++ (c_in[a.val + 1]'(s5_lt_succ_len hclen a.isLt)).ops) (fun op hop => by
            rcases List.mem_append.mp hop with h | h
            · exact ⟨s5_op_df_ge1 true _ (hb_all _ (List.getElem_mem _)) op h, h2_b _ (List.getElem_mem _) op h⟩
            · exact ⟨s5_op_df_ge1 false _ (hc_all _ (List.getElem_mem _)) op h, h2_c _ (List.getElem_mem _) op h⟩)).2
          dsimp only [kfn, u1fn, D]; rw [S5Item.dF, S5Item.dF, ← happ]; clear * - h1; omega
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        dsimp only [cost] at ih ⊢; clear * - hle ih; omega
    have hmem_nt : ∀ u : Fin (M - 1), 1 ≤ W u + u1fn u → u ∈ nt := fun u hwu => by
      have hpos : 0 < D u + W u := by
        have hle : u1fn u ≤ D u := by
          have haux : ∀ L : List S5Op, (L.filter (fun op => decide (s5OpDF op = 1))).length ≤ s5OpsDF L := by
            clear * - ; intro L; induction L with | nil => simp [s5OpsDF] | cons a r ih =>
              simp only [List.filter_cons, s5OpsDF]; split_ifs with h1; simp at h1; simp; omega; omega
          have happ : ∀ A B : List S5Op, s5OpsDF (A ++ B) = s5OpsDF A + s5OpsDF B := by
            clear * - ; intro A B; induction A with | nil => simp [s5OpsDF] | cons x xs ih => simp [s5OpsDF, ih]; omega
          dsimp only [u1fn, D]; rw [S5Item.dF, S5Item.dF, ← happ]; exact haux _
        clear * - hwu hle; omega
      exact Multiset.mem_coe.mp (by rw [hnt_ms_raw]; exact Multiset.mem_coe.mpr (List.mem_filter.mpr ⟨List.mem_finRange u, by simp [hpos]⟩))
    have happly_sep : ∀ (P1_nt P3_nt : List (Fin (M - 1))),
        (P1_nt : Multiset (Fin (M - 1))) + (P3_nt : Multiset (Fin (M - 1))) = (nt : Multiset (Fin (M - 1))) →
        P1_nt.length ≤ p - 1 → P3_nt.length ≤ q - 1 →
        (P1_nt.map cost).sum ≤ (t - M) + p - 1 → (P3_nt.map cost).sum ≤ (t - M) + q - 1 →
        1 ≤ (P1_nt.map W).sum + (P1_nt.map u1fn).sum →
        1 ≤ (P3_nt.map W).sum + (P3_nt.map u1fn).sum →
        S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
      intro P1_nt P3_nt hPms hP1l hP3l hP1s hP3s h1s h3s
      exact s5_dm2_apply_part hM3 hp2 hq3 hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen hb_all hc_all h2_b h2_c
        js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
        P1_nt P3_nt cl (by rw [hPms, hnt_ms_raw]; exact hpart_raw) hcl_z hP1l hP3l hP1s hP3s
        (by simp only [hflat_flt]
            have hc1' := hce P1_nt; have hc3' := hce P3_nt
            dsimp only [W, u1fn, kfn, cost, D] at h1s h3s hc1' hc3' hP1s hP3s
            exact ⟨by clear * - h1s; omega, by clear * - h3s; omega, by clear * - h3s; omega, by clear * - h1s; omega,
              by clear * - h1s hc1' hP1s hP1l hp2; omega, by clear * - h3s hc3' hP3s hP3l hq3; omega⟩) hd
    by_cases h00 : d_00 = 0 ∨ M = 3
    · rcases hW_sep.resolve_left hW0p with ⟨u1, u2, hne, hwu1, hwu2⟩
      rcases s5_2bin_greedy (O0 := D0) (u0 := 0) (W0 := W0) (n0 := cl.length) hM3 hp2 hpq hq3 hqt hMt1 hMpq rfl
          cost nt hnt_pw (fun u hu => by have := hnt_ge1 u hu; dsimp only [cost]; omega)
          (fun u _ => hcost_leB u) hlen_nt hnt_sum
          (fun Q1 Q3 _ => decide ((Q1.map cost).sum ≤ (Q3.map cost).sum)) with
        ⟨P1_nt, P3_nt, hPms, hP1l, hP1s, hP3l, hP3s, _⟩ | ⟨hM4, hpq_e, hqt_e, h0z, hcl0, hall_t2⟩
      · have hmem_12 : ∀ u : Fin (M - 1), 1 ≤ W u + u1fn u → u ∈ P1_nt ∨ u ∈ P3_nt := fun u hwu => by
          rcases Multiset.mem_add.mp (by rw [hPms]; exact Multiset.mem_coe.mpr (hmem_nt u hwu)) with h | h
          · exact Or.inl (Multiset.mem_coe.mp h)
          · exact Or.inr (Multiset.mem_coe.mp h)
        rcases hmem_12 u1 hwu1 with h1a | h1b <;> rcases hmem_12 u2 hwu2 with h2a | h2b
        · exact s5_dm2_W0z_side_repair hM3 hp2 hq3 hMt1 hMpq hb1 hc1 h00 b_cur c_in hblen hclen
            hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
            heb_tot hec_tot hjs_ne hsum_f P1_nt P3_nt cl (by rw [hPms, hnt_ms_raw]; exact hpart_raw) hcl_z
            (fun u hu => hnt_ge1 u (Multiset.mem_coe.mp (by rw [← hPms]; simpa [Multiset.coe_add] using Multiset.mem_coe.mpr hu)))
            hP1l hP3l hP1s hP3s hW0z hu0z (Or.inr ⟨u1, u2, h1a, h2a, hne, hwu1, hwu2⟩) hd
        · exact happly_sep P1_nt P3_nt hPms hP1l hP3l hP1s hP3s
            (by have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) h1a)
                have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) h1a)
                have h1' : 1 ≤ W u1 + u1fn u1 := hwu1; clear * - a b h1'; omega)
            (by have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) h2b)
                have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) h2b)
                have h2' : 1 ≤ W u2 + u1fn u2 := hwu2; clear * - a b h2'; omega)
        · exact happly_sep P1_nt P3_nt hPms hP1l hP3l hP1s hP3s
            (by have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) h2a)
                have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) h2a)
                have h2' : 1 ≤ W u2 + u1fn u2 := hwu2; clear * - a b h2'; omega)
            (by have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) h1b)
                have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) h1b)
                have h1' : 1 ≤ W u1 + u1fn u1 := hwu1; clear * - a b h1'; omega)
        · exact s5_dm2_W0z_side_repair hM3 hp2 hq3 hMt1 hMpq hb1 hc1 h00 b_cur c_in hblen hclen
            hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
            heb_tot hec_tot hjs_ne hsum_f P1_nt P3_nt cl (by rw [hPms, hnt_ms_raw]; exact hpart_raw) hcl_z
            (fun u hu => hnt_ge1 u (Multiset.mem_coe.mp (by rw [← hPms]; simpa [Multiset.coe_add] using Multiset.mem_coe.mpr hu)))
            hP1l hP3l hP1s hP3s hW0z hu0z (Or.inl ⟨u1, u2, h1b, h2b, hne, hwu1, hwu2⟩) hd
      · have hd0 : d_00 = 0 := h00.resolve_right (by omega)
        subst hM4; subst hpq_e; subst hqt_e
        exact s5_originA1_M4_sym (by omega) hb1 hc1 b_cur c_in hblen hclen hb_all hc_all
          js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne
          (fun hpos => by omega) (by dsimp only [D0] at h0z; omega) hW0z
          (fun u => hall_t2 u (Multiset.mem_coe.mp (by
            have hcl_nil : cl = [] := List.eq_nil_of_length_eq_zero hcl0
            rw [hnt_ms_raw]; have hp := hpart_raw; rw [hcl_nil, Multiset.coe_nil, add_zero] at hp; rw [hp]
            exact Multiset.mem_coe.mpr (List.mem_finRange u)))) hd
    · have hpos_or_pre := ((hd00_ok.resolve_left (fun h => h00 (Or.inl h))).resolve_left (fun h => h00 (Or.inr h))).2
      rcases hpos_or_pre.resolve_left hW0p with ⟨u1, u2, hne, hwu1, hwu2, hrem_bd⟩
      rcases s5_dm2_preseed_two (K0 := D0 + W0) (n0 := cl.length) hM3 hp2 hpq hq3 hqt hMt1 hMpq rfl
          cost nt hnd_nt (fun u hu => by have := hnt_ge1 u hu; dsimp only [cost]; omega)
          (fun u _ => hcost_leB u) hlen_nt (by clear * - hnt_sum; omega)
          (hmem_nt u1 hwu1) (hmem_nt u2 hwu2) hne
          (fun v _ h1 h2 => by have := hrem_bd v h1 h2; dsimp only [cost, D, W, D0, W0]; clear * - this; omega) with
        ⟨P1_nt, P3_nt, hPms, hP1l, hP1s, hP3l, hP3s, hsep12⟩
      exact happly_sep P1_nt P3_nt hPms hP1l hP3l hP1s hP3s
        (by rcases hsep12 with ⟨hm, _⟩ | ⟨hm, _⟩
            · have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hm)
              have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hm)
              have h1' : 1 ≤ W u1 + u1fn u1 := hwu1; clear * - a b h1'; omega
            · have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hm)
              have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hm)
              have h2' : 1 ≤ W u2 + u1fn u2 := hwu2; clear * - a b h2'; omega)
        (by rcases hsep12 with ⟨_, hm⟩ | ⟨_, hm⟩
            · have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hm)
              have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hm)
              have h2' : 1 ≤ W u2 + u1fn u2 := hwu2; clear * - a b h2'; omega
            · have a := List.le_sum_of_mem (List.mem_map_of_mem (f := W) hm)
              have b := List.le_sum_of_mem (List.mem_map_of_mem (f := u1fn) hm)
              have h1' : 1 ≤ W u1 + u1fn u1 := hwu1; clear * - a b h1'; omega)


/-! ##### Section 5.5f: Exact `s5FullCap` Allocator, `M = 3` Hub Swap, Re-Saturated Hub Swaps, and `s5_originA1_Dm2_finish` -/


private lemma s5_dm2_W0z_repair3 {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hhead_dom : (∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg) ∨
      (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg))
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hW0z : eb0 + ec0 = 0)
    (hu0_ex : ∃ u0 : Fin (M - 1), ∀ v : Fin (M - 1), v ≠ u0 →
      eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_all : ∀ v : Fin (M - 1),
      2 * ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) ≤
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hcost_add : ∀ v : Fin (M - 1), eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 →
      2 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) ≤ (t - M) + q - 1))
    (hswap_v_ok : ∀ (u0 v : Fin (M - 1)), v ≠ u0 →
      (b_cur[0]'(s5_lt0_len hblen hM3)).deg = 3 →
      (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3 →
      (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).deg = 2 →
      (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg = 2 →
      (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).deg = 2 + b₁ →
      (∀ w : Fin (M - 1), w ≠ u0 → (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).deg ≤ 3) →
      1 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF +
        (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF) + b₁ ≤ (t - M) + q - 1)
    (hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0)
    (hnot_caseB : ¬ ((∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  rcases hu0_ex with ⟨u0, hu0_uniq⟩
  have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
      (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
    intro L; induction L with
    | nil => intro _ h; simp at h
    | cons a r ih =>
      intro idx hidx val; cases idx with
      | zero => simp; omega
      | succ k =>
        have h := ih k (by simp at hidx; omega) val
        simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; omega
  have hsum_only : ∀ (L : List ℕ) (hL : L.length = M - 1) (k : Fin (M - 1)),
      (∀ v : Fin (M - 1), v ≠ k → L[v.val]'(by omega) = 0) → L.sum = L[k.val]'(by omega) := by
    intro L hL k hz
    have hof : L = List.ofFn (fun u : Fin (M - 1) => L[u.val]'(by omega)) := by
      apply List.ext_getElem (by simp [hL]); intro i hi _; simp
    conv_lhs => rw [hof]
    rw [List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have h0 : ∑ u ∈ Finset.univ.erase k, L[u.val]'(by omega) = 0 :=
      Finset.sum_eq_zero (fun u hu => hz u (Finset.ne_of_mem_erase hu))
    simp [h0]
  have heb_u0 : eb_int[u0.val]'(hebl.symm ▸ u0.isLt) = c₁ := by
    have hs := hsum_only eb_int hebl u0 (fun v hv => by have := hu0_uniq v hv; omega)
    clear * - hs heb_tot hW0z; omega
  have hec_u0 : ec_int[u0.val]'(hecl.symm ▸ u0.isLt) = b₁ := by
    have hs := hsum_only ec_int hecl u0 (fun v hv => by have := hu0_uniq v hv; omega)
    clear * - hs hec_tot hW0z; omega
  have hm3_of_2D : ∀ v : Fin (M - 1),
      2 * ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) ≤
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁) := h2D_all
  have hcost_add1 : ∀ v : Fin (M - 1), eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 →
      2 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) ≤ (t - M) + q - 1 := fun v hv =>
    (hcost_add v hv).1
  by_cases hd00_pos : 0 < d_00
  · let di' := d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
    let ebi' := eb_int.set u0.val (c₁ - 1)
    let eci' := ec_int.set u0.val (b₁ - 1)
    have hdi_s := hsum_set d_int u0.val (by omega) (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
    have hebi_s := hsum_set eb_int u0.val (by omega) (c₁ - 1)
    have heci_s := hsum_set ec_int u0.val (by omega) (b₁ - 1)
    exact s5_originA1_Dm2_core (d_00 := d_00 - 1) (d_start := d_start) (d_end := d_end) (eb0 := 1) (ec0 := 1)
      hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
      hb_all hc_all h2_b h2_c js je di' ebi' eci' (by simp [di', hdil]) (by simp [ebi', hebl]) (by simp [eci', hecl])
      (by dsimp only [di']; clear * - hd_tot hdi_s hd00_pos; omega)
      (by clear * - hb0_eq hd00_pos hW0z; omega) (by clear * - hc0_eq hd00_pos hW0z; omega)
      (fun i hi => by
        have h := hpt i hi
        by_cases hiu : i = u0.val
        · subst hiu; simp only [di', ebi', eci', List.getElem_set_self]
          clear * - h heb_u0 hec_u0 hb1 hc1; omega
        · simp only [di', ebi', eci', List.getElem_set_ne (Ne.symm hiu)]; exact h)
      (by dsimp only [ebi']; clear * - heb_tot hebi_s heb_u0 hW0z hc1; omega)
      (by dsimp only [eci']; clear * - hec_tot heci_s hec_u0 hW0z hb1; omega) hjs_ne hsum_f
      (fun u => by
        have h := hcost_leB u
        by_cases hu : u = u0
        · subst u; simp only [ebi', eci', List.getElem_set_self]
          clear * - h heb_u0 hec_u0 hb1 hc1; omega
        · have hne : u.val ≠ u0.val := fun he => hu (Fin.ext he)
          simp only [ebi', eci', List.getElem_set_ne (Ne.symm hne)]; exact h)
      (Or.inl (by omega)) (Or.inr (Or.inr ⟨fun v _ => hm3_of_2D v, Or.inl (by omega)⟩)) hd
  · have hd00_z : d_00 = 0 := by omega
    by_cases hds_pos : 0 < d_start
    · let di' := d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
      let ebi' := eb_int.set u0.val (c₁ - 1)
      let eci' := if js = u0 then ec_int else (ec_int.set u0.val (b₁ - 1)).set js.val 1
      have hdi_s := hsum_set d_int u0.val (by omega) (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
      have hebi_s := hsum_set eb_int u0.val (by omega) (c₁ - 1)
      have heci_l : eci'.length = M - 1 := by dsimp only [eci']; split_ifs <;> simp [hecl]
      have heci_s : 0 + eci'.sum = b₁ := by
        dsimp only [eci']; split_ifs with hje
        · clear * - hec_tot hW0z; omega
        · have hne : js.val ≠ u0.val := fun h => hje (Fin.ext h)
          have h1 := hsum_set ec_int u0.val (by omega) (b₁ - 1)
          have h2 := hsum_set (ec_int.set u0.val (b₁ - 1)) js.val (by simp [hecl]) 1
          have hget : (ec_int.set u0.val (b₁ - 1))[js.val]'(by simp [hecl]) = 0 := by
            rw [List.getElem_set_ne (Ne.symm hne)]; have := hu0_uniq js hje; omega
          rw [hget] at h2; clear * - h1 h2 hec_tot hec_u0 hW0z hb1; omega
      exact s5_originA1_Dm2_core (d_00 := 0) (d_start := d_start - 1) (d_end := d_end) (eb0 := 1) (ec0 := 0)
        hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
        hb_all hc_all h2_b h2_c js je di' ebi' eci' (by simp [di', hdil]) (by simp [ebi', hebl]) heci_l
        (by dsimp only [di']; clear * - hd_tot hdi_s hds_pos hd00_z; omega)
        (by clear * - hb0_eq hds_pos hd00_z hW0z; omega) (by clear * - hc0_eq hd00_z hW0z; omega)
        (fun i hi => by
          have h := hpt i hi
          constructor
          · by_cases hiu : i = u0.val
            · subst hiu; simp only [di', ebi', List.getElem_set_self]; clear * - h heb_u0 hc1; omega
            · simp only [di', ebi', List.getElem_set_ne (Ne.symm hiu)]; exact h.1
          · by_cases hje : js = u0
            · simp only [eci', hje, ↓reduceIte]
              by_cases hiu : i = u0.val
              · subst hiu; have hjsv : u0.val = js.val := (congrArg Fin.val hje).symm
                simp only [di', List.getElem_set_self, hjsv, eq_self, ↓reduceIte] at h ⊢; clear * - h hds_pos; omega
              · have hne_js : i ≠ js.val := by rw [hje]; exact hiu
                simp only [di', List.getElem_set_ne (Ne.symm hiu), hne_js, hiu, ↓reduceIte] at h ⊢; exact h.2
            · simp only [eci', hje, ↓reduceIte]
              have hne : js.val ≠ u0.val := fun he => hje (Fin.ext he)
              by_cases hiu : i = u0.val
              · subst hiu
                simp only [di', List.getElem_set_self, List.getElem_set_ne hne,
                  show (u0.val = js.val) = False from by simp [Ne.symm hne], ↓reduceIte] at h ⊢
                clear * - h hec_u0 hb1; omega
              · by_cases hijs : i = js.val
                · subst hijs
                  have hjsz : ec_int[js.val]'(hecl.symm ▸ js.isLt) = 0 := by have := hu0_uniq js hje; omega
                  simp only [di', List.getElem_set_ne (Ne.symm hiu), List.getElem_set_self, eq_self, ↓reduceIte] at h ⊢
                  clear * - h hjsz hds_pos; omega
                · simp only [di', List.getElem_set_ne (Ne.symm hiu), List.getElem_set_ne (Ne.symm hijs),
                    hijs, ↓reduceIte] at h ⊢; exact h.2)
        (by dsimp only [ebi']; clear * - heb_tot hebi_s heb_u0 hW0z hc1; omega) heci_s
        (fun h1 h2 => hjs_ne (by omega) h2) hsum_f
        (fun u => by
          have h := hcost_leB u
          by_cases hu : u = u0
          · subst u; dsimp only [ebi', eci']; split_ifs with hje
            · simp only [List.getElem_set_self]; clear * - h heb_u0 hc1; omega
            · have hne : js.val ≠ u0.val := fun he => hje (Fin.ext he)
              simp only [List.getElem_set_self, List.getElem_set_ne hne]
              clear * - h heb_u0 hec_u0 hb1 hc1; omega
          · have hne : u.val ≠ u0.val := fun he => hu (Fin.ext he)
            dsimp only [ebi', eci']; split_ifs with hje
            · simp only [List.getElem_set_ne (Ne.symm hne)]; exact h
            · by_cases hujs : u = js
              · subst u; have hjsz := hu0_uniq js hu
                have hne_js : js.val ≠ u0.val := fun he => hje (Fin.ext he)
                simp only [List.getElem_set_ne (Ne.symm hne_js), List.getElem_set_self]
                have hc1' := hcost_add1 js hjsz; clear * - hc1' hjsz; omega
              · have hne2 : u.val ≠ js.val := fun he => hujs (Fin.ext he)
                simp only [List.getElem_set_ne (Ne.symm hne), List.getElem_set_ne (Ne.symm hne2)]; exact h)
        (Or.inl (by omega)) (Or.inl rfl) hd
    · have hds_z : d_start = 0 := by omega
      by_cases hde_pos : 0 < d_end
      · let di' := d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
        let eci' := ec_int.set u0.val (b₁ - 1)
        let ebi' := if je = u0 then eb_int else (eb_int.set u0.val (c₁ - 1)).set je.val 1
        have hdi_s := hsum_set d_int u0.val (by omega) (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
        have heci_s := hsum_set ec_int u0.val (by omega) (b₁ - 1)
        have hebi_l : ebi'.length = M - 1 := by dsimp only [ebi']; split_ifs <;> simp [hebl]
        have hebi_s : 0 + ebi'.sum = c₁ := by
          dsimp only [ebi']; split_ifs with hje
          · clear * - heb_tot hW0z; omega
          · have hne : je.val ≠ u0.val := fun h => hje (Fin.ext h)
            have h1 := hsum_set eb_int u0.val (by omega) (c₁ - 1)
            have h2 := hsum_set (eb_int.set u0.val (c₁ - 1)) je.val (by simp [hebl]) 1
            have hget : (eb_int.set u0.val (c₁ - 1))[je.val]'(by simp [hebl]) = 0 := by
              rw [List.getElem_set_ne (Ne.symm hne)]; have := hu0_uniq je hje; omega
            rw [hget] at h2; clear * - h1 h2 heb_tot heb_u0 hW0z hc1; omega
        exact s5_originA1_Dm2_core (d_00 := 0) (d_start := d_start) (d_end := d_end - 1) (eb0 := 0) (ec0 := 1)
          hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
          hb_all hc_all h2_b h2_c js je di' ebi' eci' (by simp [di', hdil]) hebi_l (by simp [eci', hecl])
          (by dsimp only [di']; clear * - hd_tot hdi_s hde_pos hd00_z hds_z; omega)
          (by clear * - hb0_eq hd00_z hds_z hW0z; omega) (by clear * - hc0_eq hde_pos hd00_z hW0z; omega)
          (fun i hi => by
            have h := hpt i hi
            constructor
            · by_cases hje : je = u0
              · simp only [ebi', hje, ↓reduceIte]
                by_cases hiu : i = u0.val
                · subst hiu; have hjev : u0.val = je.val := (congrArg Fin.val hje).symm
                  simp only [di', List.getElem_set_self, hjev, eq_self, ↓reduceIte] at h ⊢; clear * - h hde_pos; omega
                · have hne_je : i ≠ je.val := by rw [hje]; exact hiu
                  simp only [di', List.getElem_set_ne (Ne.symm hiu), hne_je, hiu, ↓reduceIte] at h ⊢; exact h.1
              · simp only [ebi', hje, ↓reduceIte]
                have hne : je.val ≠ u0.val := fun he => hje (Fin.ext he)
                by_cases hiu : i = u0.val
                · subst hiu
                  simp only [di', List.getElem_set_self, List.getElem_set_ne hne,
                    show (u0.val = je.val) = False from by simp [Ne.symm hne], ↓reduceIte] at h ⊢
                  clear * - h heb_u0 hc1; omega
                · by_cases hije : i = je.val
                  · subst hije
                    have hjez : eb_int[je.val]'(hebl.symm ▸ je.isLt) = 0 := by have := hu0_uniq je hje; omega
                    simp only [di', List.getElem_set_ne (Ne.symm hiu), List.getElem_set_self, eq_self, ↓reduceIte] at h ⊢
                    clear * - h hjez hde_pos; omega
                  · simp only [di', List.getElem_set_ne (Ne.symm hiu), List.getElem_set_ne (Ne.symm hije),
                      hije, ↓reduceIte] at h ⊢; exact h.1
            · by_cases hiu : i = u0.val
              · subst hiu; simp only [di', eci', List.getElem_set_self]; clear * - h hec_u0 hb1; omega
              · simp only [di', eci', List.getElem_set_ne (Ne.symm hiu)]; exact h.2)
          hebi_s (by dsimp only [eci']; clear * - hec_tot heci_s hec_u0 hW0z hb1; omega)
          (fun h1 _ => by omega) hsum_f
          (fun u => by
            have h := hcost_leB u
            by_cases hu : u = u0
            · subst u; dsimp only [ebi', eci']; split_ifs with hje
              · simp only [List.getElem_set_self]; clear * - h hec_u0 hb1; omega
              · have hne : je.val ≠ u0.val := fun he => hje (Fin.ext he)
                simp only [List.getElem_set_self, List.getElem_set_ne hne]
                clear * - h heb_u0 hec_u0 hb1 hc1; omega
            · have hne : u.val ≠ u0.val := fun he => hu (Fin.ext he)
              dsimp only [ebi', eci']; split_ifs with hje
              · simp only [List.getElem_set_ne (Ne.symm hne)]; exact h
              · by_cases huje : u = je
                · subst u; have hjez := hu0_uniq je hu
                  have hne_je : je.val ≠ u0.val := fun he => hje (Fin.ext he)
                  simp only [List.getElem_set_ne (Ne.symm hne_je), List.getElem_set_self]
                  have hc1' := hcost_add1 je hjez; clear * - hc1' hjez; omega
                · have hne2 : u.val ≠ je.val := fun he => huje (Fin.ext he)
                  simp only [List.getElem_set_ne (Ne.symm hne), List.getElem_set_ne (Ne.symm hne2)]; exact h)
          (Or.inl (by omega)) (Or.inl rfl) hd
      · have hde_z : d_end = 0 := by omega
        have hb0_3 : (b_cur[0]'(s5_lt0_len hblen hM3)).deg = 3 := by clear * - hb0_eq hd00_z hds_z hW0z; omega
        have hc0_3 : (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3 := by clear * - hc0_eq hd00_z hde_z hW0z; omega
        have hdi_u0_z : d_int[u0.val]'(hdil.symm ▸ u0.isLt) = 0 := by
          have h := hpt u0.val u0.isLt; simp only [hde_z, hds_z, ite_self] at h
          rcases hhead_dom with hbd | hcd
          · have hle := hbd (b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt)) (List.getElem_mem _); clear * - h hle hb0_3 heb_u0 hc1; omega
          · have hle := hcd (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)) (List.getElem_mem _); clear * - h hle hc0_3 hec_u0 hb1; omega
        by_cases hv_z : ∃ v : Fin (M - 1), v ≠ u0 ∧ d_int[v.val]'(hdil.symm ▸ v.isLt) = 0
        · rcases hv_z with ⟨v, hv_ne, hv_di0⟩
          have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
          let c_sw := c_in.swap (u0.val + 1) (v.val + 1)
          have hcsw_len : c_sw.length = M := by simp [c_sw, hclen]
          have hcsw_ms : (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) :=
            Multiset.coe_eq_coe.mpr (List.swap_perm c_in (u0.val + 1) (v.val + 1))
          have hcsw_0 : c_sw[0]'(by omega) = c_in[0]'(s5_lt0_len hclen hM3) :=
            List.getElem_swap_of_ne (by omega) (by omega) _
          have hcsw_u0 : c_sw[u0.val + 1]'(by omega) = c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt) := by
            dsimp only [c_sw]; rw [List.getElem_swap_left, dif_pos (by omega)]
          have hcsw_v : c_sw[v.val + 1]'(by omega) = c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt) := by
            dsimp only [c_sw]; rw [List.getElem_swap_right, dif_pos (by omega)]
          have hcsw_o : ∀ i (hi : i < M), i ≠ u0.val + 1 → i ≠ v.val + 1 →
              c_sw[i]'(by omega) = c_in[i]'(by omega) := fun i hi h1 h2 =>
            List.getElem_swap_of_ne h1 h2 _
          let eci' := (ec_int.set u0.val 0).set v.val b₁
          have heci'_l : eci'.length = M - 1 := by simp [eci', hecl]
          have heci'_s : ec0 + eci'.sum = b₁ := by
            dsimp only [eci']
            have h1 := hsum_set ec_int u0.val (by omega) 0
            have h2 := hsum_set (ec_int.set u0.val 0) v.val (by simp [hecl]) b₁
            have hget : (ec_int.set u0.val 0)[v.val]'(by simp [hecl]) = 0 := by
              rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; omega
            rw [hget] at h2; clear * - h1 h2 hec_tot hec_u0 hW0z; omega
          have hcv2 : (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg = 2 := by
            have h := hpt v.val v.isLt; simp only [hds_z, ite_self] at h
            have hz := hu0_uniq v hv_ne; clear * - h hz hv_di0; omega
          have hbv2 : (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).deg = 2 := by
            have h := hpt v.val v.isLt; simp only [hde_z, ite_self] at h
            have hz := hu0_uniq v hv_ne; clear * - h hz hv_di0; omega
          have hcu0_deg : (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).deg = 2 + b₁ := by
            have h := hpt u0.val u0.isLt; simp only [hds_z, ite_self] at h
            clear * - h hdi_u0_z hec_u0; omega
          have hc_le3 : ∀ w : Fin (M - 1), w ≠ u0 → (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).deg ≤ 3 := fun w hw => by
            have h := hpt w.val w.isLt; simp only [hds_z, hde_z, ite_self] at h
            have hz := hu0_uniq w hw
            rcases hhead_dom with hbd | hcd
            · have hle := hbd (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)) (List.getElem_mem _)
              clear * - h hle hz hb0_3; omega
            · have hle := hcd (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)) (List.getElem_mem _)
              clear * - h hle hz hc0_3; omega
          have hcv_df0 : (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF = 0 := hc2_df0 _ (List.getElem_mem _) hcv2
          have hms_df : s5ItemsDF c_sw = s5ItemsDF c_in := by
            simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcsw_ms
          have hms_ds : s5ItemsDS c_sw = s5ItemsDS c_in := by
            simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcsw_ms
          have hms_cm : s5ItemsCMs c_sw = s5ItemsCMs c_in := by
            simpa [s5ItemsCMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbc)) hcsw_ms
          have hms_be : s5ItemsBExt c_sw = s5ItemsBExt c_in := by
            simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcsw_ms
          have hms_ce : s5ItemsCExt c_sw = s5ItemsCExt c_in := by
            simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcsw_ms
          rw [← hcsw_ms]
          exact s5_originA1_Dm2_core (d_00 := d_00) (d_start := d_start) (d_end := d_end) (eb0 := eb0) (ec0 := ec0)
            hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_sw hblen hcsw_len
            hb_all (fun it hit => hc_all it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit)))
            h2_b (fun it hit => h2_c it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit)))
            js je d_int eb_int eci' hdil hebl heci'_l hd_tot hb0_eq (by rw [hcsw_0]; exact hc0_eq)
            (fun i hi => by
              have h := hpt i hi
              refine ⟨h.1, ?_⟩
              by_cases hiu : i = u0.val
              · subst hiu; rw [hcsw_u0]
                simp only [eci', List.getElem_set_ne hne_val, List.getElem_set_self, hds_z, ite_self]
                clear * - hdi_u0_z hcv2; omega
              · by_cases hiv : i = v.val
                · subst hiv; rw [hcsw_v]
                  simp only [eci', List.getElem_set_self, hds_z, ite_self]
                  have hu := hpt u0.val u0.isLt; simp only [hds_z, ite_self] at hu
                  clear * - hu hdi_u0_z hv_di0 hec_u0; omega
                · rw [hcsw_o (i + 1) (by omega) (by omega) (by omega)]
                  simp only [eci', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]
                  exact h.2)
            heb_tot heci'_s hjs_ne (by rw [hms_df]; exact hsum_f)
            (fun u => by
              by_cases hu : u = u0
              · subst u; rw [hcsw_u0]; simp only [eci', List.getElem_set_ne hne_val, List.getElem_set_self]
                have h := hcost_leB u0; clear * - h hcv_df0 hec_u0 hb1; omega
              · by_cases hv' : u = v
                · subst u; rw [hcsw_v]; simp only [eci', List.getElem_set_self]
                  have hbvz := hu0_uniq v hv_ne
                  have hsw := hswap_v_ok u0 v hv_ne hb0_3 hc0_3 hbv2 hcv2 hcu0_deg hc_le3
                  clear * - hbvz hsw; omega
                · have hne1 : u.val ≠ u0.val := fun he => hu (Fin.ext he)
                  have hne2 : u.val ≠ v.val := fun he => hv' (Fin.ext he)
                  rw [hcsw_o (u.val + 1) (by omega) (by omega) (by omega)]
                  simp only [eci', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
                  exact hcost_leB u)
            (Or.inr ⟨u0, v, hv_ne.symm,
              by simp only [eci', List.getElem_set_ne hne_val, List.getElem_set_self]; clear * - heb_u0 hc1; omega,
              by simp only [eci', List.getElem_set_self]; clear * - hb1; omega⟩)
            (Or.inl hd00_z) (by rw [hms_ds]; exact hd)
        · push Not at hv_z
          by_cases hE3 : 3 ≤ b₁ + c₁
          · let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
            have hv_ne : v ≠ u0 := by
              intro h; have := congrArg Fin.val h; dsimp only [v] at this; split_ifs at this <;> simp at this <;> omega
            have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
            have hv_pos : 0 < d_int[v.val]'(hdil.symm ▸ v.isLt) := Nat.pos_of_ne_zero (hv_z v hv_ne)
            let di' := (d_int.set u0.val 1).set v.val (d_int[v.val]'(hdil.symm ▸ v.isLt) - 1)
            let ebi' := (eb_int.set u0.val (c₁ - 1)).set v.val 1
            let eci' := (ec_int.set u0.val (b₁ - 1)).set v.val 1
            have hdi'_s : di'.sum = d_int.sum := by
              dsimp only [di']
              have h1 := hsum_set d_int u0.val (by omega) 1
              have h2 := hsum_set (d_int.set u0.val 1) v.val (by simp [hdil]) (d_int[v.val]'(hdil.symm ▸ v.isLt) - 1)
              have hget : (d_int.set u0.val 1)[v.val]'(by simp [hdil]) = d_int[v.val]'(hdil.symm ▸ v.isLt) :=
                List.getElem_set_ne (Ne.symm hne_val) _
              rw [hget] at h2; clear * - h1 h2 hdi_u0_z hv_pos; omega
            have hebi'_s : eb0 + ebi'.sum = c₁ := by
              dsimp only [ebi']
              have h1 := hsum_set eb_int u0.val (by omega) (c₁ - 1)
              have h2 := hsum_set (eb_int.set u0.val (c₁ - 1)) v.val (by simp [hebl]) 1
              have hget : (eb_int.set u0.val (c₁ - 1))[v.val]'(by simp [hebl]) = 0 := by
                rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; omega
              rw [hget] at h2; clear * - h1 h2 heb_tot heb_u0 hc1; omega
            have heci'_s : ec0 + eci'.sum = b₁ := by
              dsimp only [eci']
              have h1 := hsum_set ec_int u0.val (by omega) (b₁ - 1)
              have h2 := hsum_set (ec_int.set u0.val (b₁ - 1)) v.val (by simp [hecl]) 1
              have hget : (ec_int.set u0.val (b₁ - 1))[v.val]'(by simp [hecl]) = 0 := by
                rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; omega
              rw [hget] at h2; clear * - h1 h2 hec_tot hec_u0 hb1; omega
            exact s5_originA1_Dm2_core (d_00 := d_00) (d_start := d_start) (d_end := d_end) (eb0 := eb0) (ec0 := ec0)
              hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
              hb_all hc_all h2_b h2_c js je di' ebi' eci' (by simp [di', hdil]) (by simp [ebi', hebl]) (by simp [eci', hecl])
              (by clear * - hd_tot hdi'_s; omega) hb0_eq hc0_eq
              (fun i hi => by
                have h := hpt i hi
                by_cases hiu : i = u0.val
                · subst hiu
                  simp only [di', ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
                  clear * - h hdi_u0_z heb_u0 hec_u0 hb1 hc1; omega
                · by_cases hiv : i = v.val
                  · subst hiv; have hvz := hu0_uniq v hv_ne
                    simp only [di', ebi', eci', List.getElem_set_self]
                    clear * - h hvz hv_pos; omega
                  · simp only [di', ebi', eci', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]
                    exact h)
              hebi'_s heci'_s hjs_ne hsum_f
              (fun u => by
                by_cases hu : u = u0
                · subst u; simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
                  have h := hcost_leB u0; clear * - h heb_u0 hec_u0 hb1 hc1; omega
                · by_cases hv' : u = v
                  · subst u; simp only [ebi', eci', List.getElem_set_self]
                    have h3 := (hcost_add v (hu0_uniq v hv_ne)).2 hE3; clear * - h3; omega
                  · have hne1 : u.val ≠ u0.val := fun he => hu (Fin.ext he)
                    have hne2 : u.val ≠ v.val := fun he => hv' (Fin.ext he)
                    simp only [ebi', eci', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
                    exact hcost_leB u)
              (Or.inr ⟨u0, v, hv_ne.symm,
                by simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]; clear * - hE3 hb1 hc1; omega,
                by simp only [ebi', eci', List.getElem_set_self]; omega⟩)
              (Or.inl hd00_z) hd
          · exfalso
            have hb1_1 : b₁ = 1 := by omega
            have hc1_1 : c₁ = 1 := by omega
            have hall_di : ∀ v : Fin (M - 1), v ≠ u0 → d_int[v.val]'(hdil.symm ▸ v.isLt) = 1 := fun v hv => by
              have hpos : 1 ≤ d_int[v.val]'(hdil.symm ▸ v.isLt) := Nat.pos_of_ne_zero (hv_z v hv)
              have h := hpt v.val v.isLt; simp only [hde_z, hds_z, ite_self] at h
              have hz := hu0_uniq v hv
              rcases hhead_dom with hbd | hcd
              · have hle := hbd (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)) (List.getElem_mem _); clear * - h hle hz hb0_3 hpos; omega
              · have hle := hcd (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)) (List.getElem_mem _); clear * - h hle hz hc0_3 hpos; omega
            have hall_b3 : ∀ it ∈ b_cur, it.deg = 3 := fun it hit => by
              rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
              cases i with
              | zero => exact hb0_3
              | succ j =>
                have h := hpt j (by omega); simp only [hde_z, ite_self] at h
                by_cases hju : j = u0.val
                · subst hju; clear * - h hdi_u0_z heb_u0 hc1_1; omega
                · have h1 := hall_di ⟨j, by omega⟩ (fun he => hju (congrArg Fin.val he))
                  have hz := hu0_uniq ⟨j, by omega⟩ (fun he => hju (congrArg Fin.val he))
                  dsimp only at h1 hz; clear * - h h1 hz; omega
            have hall_c3 : ∀ it ∈ c_in, it.deg = 3 := fun it hit => by
              rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
              cases i with
              | zero => exact hc0_3
              | succ j =>
                have h := hpt j (by omega); simp only [hds_z, ite_self] at h
                by_cases hju : j = u0.val
                · subst hju; clear * - h hdi_u0_z hec_u0 hb1_1; omega
                · have h1 := hall_di ⟨j, by omega⟩ (fun he => hju (congrArg Fin.val he))
                  have hz := hu0_uniq ⟨j, by omega⟩ (fun he => hju (congrArg Fin.val he))
                  dsimp only at h1 hz; clear * - h h1 hz; omega
            have hsr_eq : sr = M - 2 := by
              have hof : d_int = List.ofFn (fun x : Fin (M - 1) => d_int[x.val]'(hdil.symm ▸ x.isLt)) := by
                apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
              have hsum_fn : d_int.sum = ∑ x : Fin (M - 1), d_int[x.val]'(hdil.symm ▸ x.isLt) := by
                rw [congrArg List.sum hof, List.sum_ofFn]
              rw [hsum_fn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)] at hd_tot
              have h1 : ∑ x ∈ Finset.univ.erase u0, d_int[x.val]'(hdil.symm ▸ x.isLt) = M - 2 := by
                rw [Finset.sum_congr rfl (fun x hx => hall_di x (Finset.ne_of_mem_erase hx))]
                simp; omega
              clear * - hd_tot h1 hdi_u0_z hd00_z hds_z hde_z; omega
            exact hnot_caseB ⟨hall_b3, hall_c3, hsr_eq, hb1_1, hc1_1⟩


private lemma s5_dm2_caseB_tail_zero {d M p q t : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hb_deg3 : ∀ it ∈ b_cur, it.deg = 3) (hc_deg3 : ∀ it ∈ c_in, it.deg = 3)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op = 2)
    (hc_nil : ∀ it ∈ c_in, it.ops = [])
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + 2)
    (hd : d = p + q + t + (M - 2) + s5ItemsDS b_cur)
    (htail_z : ∀ i (hi : i < M - 1), (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).ops = []) :
    S5Dm2Cert (d) (p) (q) (t) ((M - 2)) (1) (1) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hc_ds0 : s5ItemsDS c_in = 0 := by
    have : c_in.map S5Item.ds = List.replicate M 0 := by
      apply List.ext_getElem (by simp [hclen]); intro i hi _
      simp [S5Item.ds, hc_nil _ (List.getElem_mem _), s5OpsDS]
    simp [s5ItemsDS, this]
  have hc_df0 : s5ItemsDF c_in = 0 := by
    have : c_in.map S5Item.dF = List.replicate M 0 := by
      apply List.ext_getElem (by simp [hclen]); intro i hi _
      simp [S5Item.dF, hc_nil _ (List.getElem_mem _), s5OpsDF]
    simp [s5ItemsDF, this]
  have h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2 := fun it hit op hop => by
    rw [hc_nil it hit] at hop; simp at hop
  · let u0 : Fin (M - 1) := ⟨0, by omega⟩
    let cl : List (Fin (M - 1)) := (List.finRange (M - 1)).tail
    have hfin_cons : List.finRange (M - 1) = u0 :: cl := by
      apply List.ext_getElem (by simp [cl]; omega)
      intro i hi _; cases i with
      | zero => simp [u0]
      | succ j => simp [cl, List.getElem_tail]
    have hcl_len : cl.length = M - 2 := by have := congrArg List.length hfin_cons; simp at this; omega
    have hdi_def : (0 :: List.replicate (M - 2) 1).length = M - 1 := by simp; omega
    have hbi_def : (1 :: List.replicate (M - 2) 0).length = M - 1 := by simp; omega
    have hci_def : (1 :: List.replicate (M - 2) 0).length = M - 1 := by simp; omega
    have hpt_z : ∀ i (hi : i < M - 1),
        2 + (0 :: List.replicate (M - 2) 1)[i]'(by omega) + (if i = u0.val then 0 else 0) +
          (1 :: List.replicate (M - 2) 0)[i]'(by omega) = (b_cur[i + 1]'(by omega)).deg ∧
        2 + (0 :: List.replicate (M - 2) 1)[i]'(by omega) + (if i = u0.val then 0 else 0) +
          (1 :: List.replicate (M - 2) 0)[i]'(by omega) = (c_in[i + 1]'(by omega)).deg := fun i hi => by
      have hb3 := hb_deg3 (b_cur[i + 1]'(by omega)) (List.getElem_mem _)
      have hc3 := hc_deg3 (c_in[i + 1]'(by omega)) (List.getElem_mem _)
      cases i with
      | zero => simp [hb3, hc3]
      | succ j => simp [hb3, hc3]
    have hcl_z : ∀ u ∈ cl, (b_cur[u.val + 1]'(by omega)).dF + (c_in[u.val + 1]'(by omega)).dF +
        ((1 :: List.replicate (M - 2) 0)[u.val]'(by simp; omega) + (1 :: List.replicate (M - 2) 0)[u.val]'(by simp; omega)) = 0 := fun u hu => by
      have hu_pos : 1 ≤ u.val := by
        have hnd := List.nodup_finRange (M - 1); rw [hfin_cons] at hnd
        have hne : u ≠ u0 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hu)
        have : u.val ≠ 0 := fun h => hne (Fin.ext h); omega
      have hb_o := htail_z u.val u.isLt
      have hc_o := hc_nil (c_in[u.val + 1]'(by omega)) (List.getElem_mem _)
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : u.val ≠ 0) with ⟨j, hj⟩
      simp only [S5Item.dF, hb_o, hc_o, s5OpsDF]; simp [hj]
    have hcl_ne : cl ≠ [] := by intro h; rw [h] at hcl_len; simp at hcl_len; omega
    cases hcl_eq : cl with
    | nil => exact (hcl_ne hcl_eq).elim
    | cons w cl' =>
      have hw_z := hcl_z w (by simp [hcl_eq])
      have hb0_3 := (hb_deg3 (b_cur[0]'(s5_lt0_len hblen hM3)) (List.getElem_mem _)).symm
      have hc0_3 := (hc_deg3 (c_in[0]'(s5_lt0_len hclen hM3)) (List.getElem_mem _)).symm
      have hc1_nil := hc_nil (c_in[1]'(s5_lt1_len hclen hM3)) (List.getElem_mem _)
      have hcl'_len : cl'.length = M - 3 := by
        have := congrArg List.length hcl_eq; simp at this; clear * - this hcl_len hM3; omega
      have hc0_nil : (c_in[0]'(s5_lt0_len hclen hM3)).ops = [] := hc_nil _ (List.getElem_mem _)
      have hb0_df_eq : (b_cur[0]'(s5_lt0_len hblen hM3)).dF = s5ItemsDF b_cur := by
        have hsp := s5e1_itemsDF_split b_cur hblen (by clear * - hM3; omega)
        have htz : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b_cur[u.val + 1]'(by omega)).dF)).sum = 0 :=
          List.sum_eq_zero (fun x hx => by
            rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
            simp [S5Item.dF, htail_z u.val u.isLt, s5OpsDF])
        clear * - hsp htz; omega
      have hu0_op : (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length = 0 := by
        rw [List.filter_eq_nil_iff.mpr (fun op hop => by
          rw [hc0_nil, List.append_nil] at hop
          have := h2_b _ (List.getElem_mem _) op hop; simp [this])]
        rfl
      have hk0_eq : 2 * (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).length = s5ItemsDF b_cur := by
        have hsp := (s5_ops_split_le2 ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops) (fun op hop => by
          rw [hc0_nil, List.append_nil] at hop
          have := h2_b _ (List.getElem_mem _) op hop; omega)).2
        rw [hu0_op, add_zero] at hsp
        rw [hsp, hc0_nil, List.append_nil]; exact hb0_df_eq
      by_cases hp3 : 3 ≤ p
      · by_cases hev : (t - M) % 2 = 0
        · exact s5_dm2_apply_part (d_00 := 0) (d_start := 0) (d_end := 0) (eb0 := 0) (ec0 := 0)
            hM3 hp2 hq3 hMt1 hMpq le_rfl le_rfl b_cur c_in hblen hclen
            hb_all hc_all (fun it hit op hop => by have := h2_b it hit op hop; omega) h2_c
            u0 u0 (0 :: List.replicate (M - 2) 1) (1 :: List.replicate (M - 2) 0) (1 :: List.replicate (M - 2) 0)
            hdi_def hbi_def hci_def (by simp) hb0_3 hc0_3
            hpt_z (by simp) (by simp) (fun h => by omega) (by omega)
            [u0] [] cl (by rw [hfin_cons]; simp [← Multiset.cons_coe]) hcl_z
            (by simp; omega) (by simp)
            (by simp [u0, S5Item.dF, htail_z 0 (by omega), hc1_nil, s5OpsDF]; omega)
            (by simp)
            (by refine ⟨by simp [u0], by simp [hcl_len]; omega, by simp [u0]; omega,
                  by simp [u0], by omega, by omega⟩)
            (by clear * - hd hc_ds0; omega)
        · by_cases hclq : 1 ≤ cl'.length ∨ q % 2 = 0
          · exact s5_dm2_apply_l2 (d_00 := 0) (d_start := 0) (d_end := 0) (eb0 := 0) (ec0 := 0)
              hM3 hp2 hq3 hMt1 (Or.inl rfl) b_cur c_in hblen hclen
              hb_all hc_all (fun it hit op hop => by have := h2_b it hit op hop; omega) h2_c
              u0 u0 (0 :: List.replicate (M - 2) 1) (1 :: List.replicate (M - 2) 0) (1 :: List.replicate (M - 2) 0)
              hdi_def hbi_def hci_def (by simp) hb0_3 hc0_3
              hpt_z (by simp) (by simp) (fun h => by omega) (by omega)
              [u0] [] cl' w 2 (Or.inr rfl)
              (by rw [hfin_cons, hcl_eq]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
              (fun u hu => hcl_z u (by simp [hcl_eq, hu]))
              (by simp; omega) (by simp; clear * - hq3 hw_z; omega)
              (by have hDw : (b_cur[w.val + 1]'(by omega)).dF + (c_in[w.val + 1]'(by omega)).dF +
                    ((1 :: List.replicate (M - 2) 0)[w.val]'(by simp; omega) + (1 :: List.replicate (M - 2) 0)[w.val]'(by simp; omega)) = 0 := hw_z
                  simp only [u0, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
                    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.getElem_cons_zero, htail_z 0 (by omega), hc1_nil,
                    List.filter_nil, show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte, hDw]
                  have hk0' := hk0_eq; have hu0' := hu0_op
                  clear * - hev hclq hcl'_len hM3 hp3 hp2 hpq hq3 hqt hMt1 hMpq hsum_f hk0' hu0'; omega)
              (by clear * - hd hc_ds0; omega)
          · exact s5_dm2_apply_l2 (d_00 := 0) (d_start := 0) (d_end := 0) (eb0 := 0) (ec0 := 0)
              hM3 hp2 hq3 hMt1 (Or.inl rfl) b_cur c_in hblen hclen
              hb_all hc_all (fun it hit op hop => by have := h2_b it hit op hop; omega) h2_c
              u0 u0 (0 :: List.replicate (M - 2) 1) (1 :: List.replicate (M - 2) 0) (1 :: List.replicate (M - 2) 0)
              hdi_def hbi_def hci_def (by simp) hb0_3 hc0_3
              hpt_z (by simp) (by simp) (fun h => by omega) (by omega)
              [] [u0] cl' w 1 (Or.inl rfl)
              (by rw [hfin_cons, hcl_eq]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
              (fun u hu => hcl_z u (by simp [hcl_eq, hu]))
              (by simp; clear * - hp3 hw_z; omega) (by simp; clear * - hq3 hpq hp3; omega)
              (by have hDw : (b_cur[w.val + 1]'(by omega)).dF + (c_in[w.val + 1]'(by omega)).dF +
                    ((1 :: List.replicate (M - 2) 0)[w.val]'(by simp; omega) + (1 :: List.replicate (M - 2) 0)[w.val]'(by simp; omega)) = 0 := hw_z
                  simp only [u0, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
                    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.getElem_cons_zero, htail_z 0 (by omega), hc1_nil,
                    List.filter_nil, show ((1 : Fin 3) = (2 : Fin 3)) = False from by decide, ↓reduceIte, hDw]
                  have hk0' := hk0_eq; have hu0' := hu0_op
                  clear * - hev hclq hcl'_len hM3 hp3 hp2 hpq hq3 hqt hMt1 hMpq hsum_f hk0' hu0'; omega)
              (by clear * - hd hc_ds0; omega)
      · have hp_2 : p = 2 := by omega
        by_cases hev : (t - M) % 2 = 0
        · exact s5_dm2_apply_part (d_00 := 0) (d_start := 0) (d_end := 0) (eb0 := 0) (ec0 := 0)
            hM3 hp2 hq3 hMt1 hMpq le_rfl le_rfl b_cur c_in hblen hclen
            hb_all hc_all (fun it hit op hop => by have := h2_b it hit op hop; omega) h2_c
            u0 u0 (0 :: List.replicate (M - 2) 1) (1 :: List.replicate (M - 2) 0) (1 :: List.replicate (M - 2) 0)
            hdi_def hbi_def hci_def (by simp) hb0_3 hc0_3
            hpt_z (by simp) (by simp) (fun h => by omega) (by omega)
            [] [u0] cl (by rw [hfin_cons]; simp [← Multiset.cons_coe]) hcl_z
            (by simp) (by simp; omega) (by simp)
            (by simp [u0, S5Item.dF, htail_z 0 (by omega), hc1_nil, s5OpsDF]; omega)
            (by refine ⟨by simp [hcl_len]; omega, by simp [u0], by simp [u0],
                  by simp [u0]; omega, by omega, by omega⟩)
            (by clear * - hd hc_ds0; omega)
        · exact s5_dm2_apply_l2 (d_00 := 0) (d_start := 0) (d_end := 0) (eb0 := 0) (ec0 := 0)
            hM3 hp2 hq3 hMt1 (Or.inl rfl) b_cur c_in hblen hclen
            hb_all hc_all (fun it hit op hop => by have := h2_b it hit op hop; omega) h2_c
            u0 u0 (0 :: List.replicate (M - 2) 1) (1 :: List.replicate (M - 2) 0) (1 :: List.replicate (M - 2) 0)
            hdi_def hbi_def hci_def (by simp) hb0_3 hc0_3
            hpt_z (by simp) (by simp) (fun h => by omega) (by omega)
            [] [u0] cl' w 2 (Or.inr rfl)
            (by rw [hfin_cons, hcl_eq]; simp only [← Multiset.cons_coe, ← Multiset.singleton_add]; abel)
            (fun u hu => hcl_z u (by simp [hcl_eq, hu]))
            (by simp; omega) (by simp; clear * - hMpq hp_2 hM3 hw_z; omega)
            (by simp only [u0, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
                  List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.getElem_cons_zero, htail_z 0 (by omega), hc1_nil,
                  List.filter_nil, show ((2 : Fin 3) = (1 : Fin 3)) = False from by decide, ↓reduceIte]
                have hDw : (b_cur[w.val + 1]'(by omega)).dF + (c_in[w.val + 1]'(by omega)).dF +
                  ((1 :: List.replicate (M - 2) 0)[w.val]'(by simp; omega) + (1 :: List.replicate (M - 2) 0)[w.val]'(by simp; omega)) = 0 := hw_z
                have hk0' := hk0_eq; have hu0' := hu0_op
                clear * - hev hcl'_len hM3 hp_2 hp2 hpq hq3 hqt hMt1 hMpq hsum_f hDw hk0' hu0'; omega)
            (by clear * - hd hc_ds0; omega)


private lemma s5_dm2_caseB_finish {d M p q t : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hb_deg3 : ∀ it ∈ b_cur, it.deg = 3) (hc_deg3 : ∀ it ∈ c_in, it.deg = 3)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op = 2)
    (hc_nil : ∀ it ∈ c_in, it.ops = [])
    (hb_partC : ∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k)
    (_hb0_max : ∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + 2)
    (hd : d = p + q + t + (M - 2) + s5ItemsDS b_cur) :
    S5Dm2Cert (d) (p) (q) (t) ((M - 2)) (1) (1) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  by_cases htail_z : ∀ i (hi : i < M - 1), (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).ops = []
  · exact s5_dm2_caseB_tail_zero hM3 hp2 hpq hq3 hqt hMt1 hMpq b_cur c_in hblen hclen
      hb_all hc_all hb_deg3 hc_deg3 h2_b hc_nil hsum_f hd htail_z
  · intro n bf cf _ _ hbm _ _ hnp
    push Not at htail_z
    rcases htail_z with ⟨i0, hi0, hne_ops⟩
    let it0 := b_cur[i0 + 1]'(by clear * - hblen hi0; omega)
    cases hops_eq : it0.ops with
    | nil => exact (hne_ops hops_eq).elim
    | cons op0 rest =>
      have hop0_mem : op0 ∈ it0.ops := by simp [hops_eq]
      rcases hb_partC it0 (List.getElem_mem _) op0 hop0_mem with ⟨y, k, rfl⟩
      have hit_bf : it0 ∈ bf := Multiset.mem_coe.mp (hbm.symm ▸ Multiset.mem_coe.mpr (List.getElem_mem _))
      exact (hnp it0 hit_bf _ hop0_mem y k rfl).elim

private lemma s5_originA1_Dm2_from_alloc {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hhead_dom : (∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg) ∨
      (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg))
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hb0_eq : 3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc0_eq : 3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
        (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
        (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hjs_ne : 0 < d_start → 0 < d_end → js ≠ je)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_all : ∀ v : Fin (M - 1),
      2 * ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) ≤
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hcost_add : eb0 + ec0 = 0 →
      (∃ u0 : Fin (M - 1), ∀ v : Fin (M - 1), v ≠ u0 →
        eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0) →
      ∀ v : Fin (M - 1), eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 →
      2 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) ≤ (t - M) + q - 1))
    (hswap_v_ok : ∀ (u0 v : Fin (M - 1)), v ≠ u0 →
      (b_cur[0]'(s5_lt0_len hblen hM3)).deg = 3 →
      (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3 →
      (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).deg = 2 →
      (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg = 2 →
      (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).deg = 2 + b₁ →
      (∀ w : Fin (M - 1), w ≠ u0 → (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).deg ≤ 3) →
      1 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF +
        (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF) + b₁ ≤ (t - M) + q - 1)
    (hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0)
    (hd00_W0 : d_00 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0)
    (hcaseB_guard : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF) ∧
      0 < s5ItemsDF b_cur)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hd00_ok : d_00 = 0 ∨ M = 3 ∨
      (∀ u : Fin (M - 1), (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length = 0 →
        2 * ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁)) ∧
      ((1 ≤ (eb0 + ec0) + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length) ∨
        ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
            (((b_cur[u1.val + 1]'(s5_lt_succ_len hblen u1.isLt)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
          1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
            (((b_cur[u2.val + 1]'(s5_lt_succ_len hblen u2.isLt)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
          ∀ v : Fin (M - 1), v ≠ u1 → v ≠ u2 →
            1 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) +
              (eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt)) ≤
              (t - M) + ((b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF) + (eb0 + ec0) + 1) := by
    rcases hd00_W0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨fun u _ => by have := h2D_all u; clear * - this hb1 hc1; omega, Or.inl (by omega)⟩)
  by_cases hsep : 1 ≤ (eb0 + ec0) + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∨
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
          (((b_cur[u1.val + 1]'(s5_lt_succ_len hblen u1.isLt)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length ∧
        1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
          (((b_cur[u2.val + 1]'(s5_lt_succ_len hblen u2.isLt)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op : S5Op => decide (s5OpDF op = 1))).length
  · exact s5_originA1_Dm2_core (d_00 := d_00) (d_start := d_start) (d_end := d_end) (eb0 := eb0) (ec0 := ec0)
      hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
      hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
      heb_tot hec_tot hjs_ne hsum_f hcost_leB hsep hd00_ok hd
  · push Not at hsep
    have hW0z : eb0 + ec0 = 0 := by omega
    have hu0z : (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length = 0 := by omega
    have hex_u0 : ∃ u0 : Fin (M - 1), 1 ≤ eb_int[u0.val]'(hebl.symm ▸ u0.isLt) + ec_int[u0.val]'(hecl.symm ▸ u0.isLt) := by
      by_contra hall0; push Not at hall0
      have hz : eb_int.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have := hall0 ⟨i, by omega⟩; dsimp only at this; omega)
      clear * - hz heb_tot hW0z hc1; omega
    rcases hex_u0 with ⟨u0, hu0_pos⟩
    have hu0_uniq : ∀ v : Fin (M - 1), v ≠ u0 → eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 := fun v hv => by
      have := hsep.2 u0 v hv.symm (by omega); omega
    by_cases hcb : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1
    · rcases hcaseB_guard hcb with ⟨hc_nil, hb_pC, hb0_max, _⟩
      rcases hcb with ⟨hb3, hc3, hsr_eq, hb1_1, hc1_1⟩
      subst hsr_eq hb1_1 hc1_1
      have hc_df0 : s5ItemsDF c_in = 0 := by
        have : c_in.map S5Item.dF = List.replicate M 0 := by
          apply List.ext_getElem (by simp [hclen]); intro i hi _; simp [S5Item.dF, hc_nil _ (List.getElem_mem _), s5OpsDF]
        simp [s5ItemsDF, this]
      have hc_ds0 : s5ItemsDS c_in = 0 := by
        have : c_in.map S5Item.ds = List.replicate M 0 := by
          apply List.ext_getElem (by simp [hclen]); intro i hi _; simp [S5Item.ds, hc_nil _ (List.getElem_mem _), s5OpsDS]
        simp [s5ItemsDS, this]
      by_cases hu0_has1 : 1 ≤ ((b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length
      · let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
        have hv_ne : v ≠ u0 := by
          intro h; have := congrArg Fin.val h; dsimp only [v] at this; split_ifs at this <;> simp at this <;> omega
        have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
        let b_sw := b_cur.swap (u0.val + 1) (v.val + 1)
        have hbsw_len : b_sw.length = M := by simp [b_sw, hblen]
        have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) :=
          Multiset.coe_eq_coe.mpr (List.swap_perm b_cur (u0.val + 1) (v.val + 1))
        have hms_w : s5ItemsWMs b_sw = s5ItemsWMs b_cur := by
          simpa only [s5ItemsWMs, Multiset.map_coe] using
            congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbsw_ms
        have hms_be : s5ItemsBExt b_sw = s5ItemsBExt b_cur := by
          simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using
            congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbsw_ms
        have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt b_cur := by
          simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using
            congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbsw_ms
        have hms_df : s5ItemsDF b_sw = s5ItemsDF b_cur := by
          simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using
            congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbsw_ms
        have hms_ds : s5ItemsDS b_sw = s5ItemsDS b_cur := by
          simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using
            congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbsw_ms
        have hd00_z : d_00 = 0 := by
          have := hb3 (b_cur[0]'(s5_lt0_len hblen hM3)) (List.getElem_mem _)
          clear * - this hb0_eq; omega
        have hb_sw0 : b_sw[0]'(s5_lt0_len hbsw_len hM3) = b_cur[0]'(s5_lt0_len hblen hM3) := by
          dsimp only [b_sw]; exact List.getElem_swap_of_ne (by omega) (by omega) _
        have hres := s5_originA1_Dm2_core (d := d) (d_00 := d_00) (d_start := d_start) (d_end := d_end) (eb0 := eb0) (ec0 := ec0)
          hM3 hp2 hpq hq3 hqt hMt1 hMpq le_rfl le_rfl b_sw c_in hbsw_len hclen
          (fun it hit => hb_all it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) hc_all
          (fun it hit => h2_b it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) h2_c
          js je d_int eb_int ec_int hdil hebl hecl hd_tot
          (by rw [hb_sw0]; exact hb0_eq)
          hc0_eq
          (fun i hi => by
            have h := hpt i hi
            have hb3_s := hb3 (b_sw[i + 1]'(s5_lt_succ_len hbsw_len hi))
              (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr (List.getElem_mem _)))
            have hb3_o := hb3 (b_cur[i + 1]'(s5_lt_succ_len hblen hi)) (List.getElem_mem _)
            exact ⟨by clear * - h hb3_s hb3_o; omega, h.2⟩)
          heb_tot hec_tot hjs_ne (by rw [hms_df]; exact hsum_f)
          (fun u => by
            have hcu0 : (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF = 0 := by
              simp [S5Item.dF, hc_nil _ (List.getElem_mem _), s5OpsDF]
            have hdu_le : (b_sw[u.val + 1]'(s5_lt_succ_len hbsw_len u.isLt)).dF ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF :=
              hb0_max _ (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr (List.getElem_mem _)))
            have h2d : 2 * (b_sw[u.val + 1]'(s5_lt_succ_len hbsw_len u.isLt)).dF ≤ s5ItemsDF b_sw := by
              have h0u : (b_sw[0]'(s5_lt0_len hbsw_len hM3)).dF + (b_sw[u.val + 1]'(s5_lt_succ_len hbsw_len u.isLt)).dF ≤ s5ItemsDF b_sw := by
                have hsp := s5e1_itemsDF_split b_sw hbsw_len (by clear * - hM3; omega)
                have hmem := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : Fin (M - 1) => (b_sw[x.val + 1]'(s5_lt_succ_len hbsw_len x.isLt)).dF) (List.mem_finRange u))
                clear * - hsp hmem; omega
              rw [hb_sw0] at h0u; clear * - h0u hdu_le; omega
            have hwu_le : eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt) ≤ 2 := by
              have h1 := List.le_sum_of_mem (List.getElem_mem (l := eb_int) (n := u.val) (hebl.symm ▸ u.isLt))
              have h2 := List.le_sum_of_mem (List.getElem_mem (l := ec_int) (n := u.val) (hecl.symm ▸ u.isLt))
              clear * - h1 h2 heb_tot hec_tot; omega
            by_cases hq4 : 4 ≤ q
            · clear * - h2d hcu0 hwu_le hsum_f hms_df hc_df0 hp2 hpq hq4 hqt hMt1 hM3; omega
            · have hq3_eq : q = 3 := by clear * - hq3 hq4; omega
              by_cases hD1 : s5ItemsDF b_cur ≤ 1
              · clear * - h2d hms_df hD1 hcu0 hwu_le hq3_eq hMt1; omega
              · clear * - h2d hms_df hD1 hcu0 hwu_le hsum_f hc_df0 hp2 hpq hq3_eq hqt hMt1 hM3; omega)
          (Or.inr ⟨u0, v, hv_ne.symm, by clear * - hu0_pos; omega, by
            have hbv : b_sw[v.val + 1]'(s5_lt_succ_len hbsw_len v.isLt) = b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt) := by
              dsimp only [b_sw]; rw [List.getElem_swap_right, dif_pos (by clear * - hblen; omega)]
            rw [hbv]; simp only [List.filter_append, List.length_append]; clear * - hu0_has1; omega⟩)
          (Or.inl hd00_z) (by rw [hms_ds]; exact hd)
        rw [← hbsw_ms]; exact hres
      · have h2_eq : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op = 2 := fun it hit op hop => by
          have hle := h2_b it hit op hop
          have hge1 : 1 ≤ s5OpDF op := by
            rcases hb_pC it hit op hop with ⟨y, k, rfl⟩
            have hv := ((s5e1_s5OpsValid_iff true it.ops).mp (hb_all it hit).2 _ hop).2
            simp [s5OpValid] at hv; simp [s5OpDF]; omega
          by_contra hne2
          have h1 : s5OpDF op = 1 := by omega
          rcases List.getElem_of_mem hit with ⟨idx, hidx, rfl⟩
          cases idx with
          | zero =>
            have hmem : op ∈ ((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1)) :=
              List.mem_filter.mpr ⟨List.mem_append_left _ hop, by simp [h1]⟩
            have := List.length_pos_of_mem hmem; omega
          | succ j =>
            by_cases hju : j = u0.val
            · subst hju
              have hmem : op ∈ (b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt)).ops.filter (fun op => decide (s5OpDF op = 1)) :=
                List.mem_filter.mpr ⟨hop, by simp [h1]⟩
              have := List.length_pos_of_mem hmem; omega
            · have hv_u0 := hsep.2 u0 ⟨j, by clear * - hidx hblen; omega⟩ (fun h => hju (congrArg Fin.val h).symm) (by clear * - hu0_pos; omega)
              dsimp only at hv_u0
              have hmem : op ∈ ((b_cur[j + 1]'(by clear * - hidx hblen; omega)).ops ++ (c_in[j + 1]'(by clear * - hidx hblen hclen; omega)).ops).filter (fun op => decide (s5OpDF op = 1)) :=
                List.mem_filter.mpr ⟨List.mem_append_left _ hop, by simp [h1]⟩
              have hpos := List.length_pos_of_mem hmem; clear * - hpos hv_u0; omega
        exact s5_dm2_caseB_finish hM3 hp2 hpq hq3 hqt hMt1 hMpq b_cur c_in hblen hclen hb_all hc_all
          hb3 hc3 h2_eq hc_nil hb_pC hb0_max (by clear * - hsum_f hc_df0; omega) (by clear * - hd hc_ds0; omega)
    · exact s5_dm2_W0z_repair3 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
        hb_all hc_all h2_b h2_c hhead_dom js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq
        hpt heb_tot hec_tot hjs_ne hsum_f hW0z ⟨u0, hu0_uniq⟩ hcost_leB h2D_all (hcost_add hW0z ⟨u0, hu0_uniq⟩) hswap_v_ok hc2_df0 hcb hd


private lemma s5_originA1_Dm2_fc_or_D0 {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (b_cur[i]'(by omega)).deg = 2 →
      2 * (b_cur[i]'(by omega)).dF ≤ s5ItemsDF b_cur + 2)
    (hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0)
    (hnot33_D0 : s5ItemsDF b_cur + s5ItemsDF c_in = 0 →
      ¬ ((b_cur[0]'(s5_lt0_len hblen hM3)).deg = 3 ∧ (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3))
    (hcaseB_guard : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF) ∧
      0 < s5ItemsDF b_cur)
    (hsr : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∨
      (sr ≤ s5FullCap b_cur c_in ∧
        (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in ∨
          (b_cur[0]'(s5_lt0_len hblen hM3)).deg + (c_in[0]'(s5_lt0_len hclen hM3)).deg - 6 >
            2 * (sr - s5DcapInt b_cur c_in) -
              (min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
                (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.2.deg - x.1.deg)).foldr max 0) +
               min ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3)
                (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.1.deg - x.2.deg)).foldr max 0))) ∧
        (∀ u : Fin (M - 1),
          2 * ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) ≤
            s5ItemsDF b_cur + s5ItemsDF c_in)))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (hcase : ¬ (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in ∨ sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∨
      s5ItemsDF b_cur + s5ItemsDF c_in = 0) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
    hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
  have hc2 : ∀ it ∈ c_in, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb_dom : ∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => exact le_rfl
    | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hc_dom : ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with
    | zero => exact le_rfl
    | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hswap_v_lex_c : ∀ (b_in : List S5Item) (hbin : b_in.length = M)
      (h2D_in : ∀ i (hi : i < M), (b_in[i]'(by omega)).deg = 2 → 2 * (b_in[i]'(by omega)).dF ≤ s5ItemsDF b_in + 2)
      (hdf_in : s5ItemsDF b_in = s5ItemsDF b_cur),
      ∀ (u0 v : Fin (M - 1)), v ≠ u0 →
        (b_in[0]'(s5_lt0_len hbin hM3)).deg = 3 →
        (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3 →
        (b_in[v.val + 1]'(s5_lt_succ_len hbin v.isLt)).deg = 2 →
        (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg = 2 →
        (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).deg = 2 + b₁ →
        (∀ w : Fin (M - 1), w ≠ u0 → (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).deg ≤ 3) →
        1 + ((b_in[v.val + 1]'(s5_lt_succ_len hbin v.isLt)).dF +
          (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF) + b₁ ≤ (t - M) + q - 1 := by
    intro b_in hbin h2D_in hdf_in u0 v _ _ hc0_3 hbv2 _ hcu0 _
    have hlex := List.pairwise_iff_getElem.mp hcpw_lex 0 (u0.val + 1) (by omega) (by omega) (by omega)
    dsimp only [s5LexItems] at hlex
    have hb1_eq : b₁ = 1 := by clear * - hlex hc0_3 hcu0 hb1; omega
    have hcu_le_c0 : (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF ≤ (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
      clear * - hlex hc0_3 hcu0 hb1_eq; omega
    have hc0_sum : (c_in[0]'(s5_lt0_len hclen hM3)).dF + (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF ≤ s5ItemsDF c_in := by
      have hsp := s5e1_itemsDF_split c_in hclen (by clear * - hM3; omega)
      have hm := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : Fin (M - 1) => (c_in[x.val + 1]'(s5_lt_succ_len hclen x.isLt)).dF) (List.mem_finRange u0))
      clear * - hsp hm; omega
    have h2b := h2D_in (v.val + 1) (by omega) hbv2
    clear * - hcu_le_c0 hc0_sum h2b hdf_in hb1_eq hsum_f hp2 hpq hq3 hqt hMt1 hM3 hc1; omega
  by_cases hfc_only : ¬ (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in ∨
      sr ≤ s5DcapAll b_cur c_in ∨ M = 3)
  · rcases hsr with h | ⟨hfc, hW0_ineq, h2D_all⟩
    · exfalso; exact hfc_only (by rcases h with h1 | h2; exact Or.inr (Or.inl h1); exact Or.inr (Or.inr h2))
    · rcases s5_diag_fullCap_alloc b_cur c_in hM3 hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hfc with
        ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
         hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, hd00_bd, _, hds_le, hde_le, hdi_le, hdi_eq_of⟩
      have hd00_pos : 0 < d00 := by
        by_contra h0; have : d00 = 0 := by omega
        have hsr_le : sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in := by
          have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
          have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
          dsimp only [s5EndCap]; rw [hhd_b, hhd_c]; clear * - hdt hdi_le hds_le hde_le this; omega
        exact hfc_only (Or.inl hsr_le)
      have hW0_pos : 1 ≤ eb0 + ec0 := by
        rcases hW0_ineq with hend | hineq
        · exact (hfc_only (Or.inl hend)).elim
        · rcases hdi_eq_of hd00_pos with ⟨hdi_eq, hds_eq, hde_eq⟩
          rw [← hds_eq, ← hde_eq] at hineq
          clear * - hdt hdi_eq hb0e hc0e hineq; omega
      exact s5_originA1_Dm2_from_alloc hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
        hb_all hc_all h2_b h2_c (Or.inl hb_dom) js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt
        hebt hect hne hsum_f
        (fun u => by
          have h2d := h2D_all u
          have hx := hxor (by omega) u.val u.isLt
          have hbd := hd00_bd hd00_pos u.val u.isLt
          have hble : ebi[u.val]'(by omega) ≤ c₁ := by
            have := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (by omega)); omega
          have hcle : eci[u.val]'(by omega) ≤ b₁ := by
            have := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (by omega)); omega
          have h2w : 2 * (ebi[u.val]'(by omega) + eci[u.val]'(by omega)) ≤ b₁ + c₁ + M - 4 := by
            rcases hx with hb0' | hc0'
            · clear * - hb0' hbd hcle hdt hd00_pos hsrc; omega
            · clear * - hc0' hbd hble hdt hd00_pos hsrb; omega
          clear * - h2d h2w hsum_f hp2 hpq hq3 hqt hMt1 hM3; omega)
        (fun v => by have := h2D_all v; omega) (fun hW0z _ => by omega) (hswap_v_lex_c b_cur hblen h2D_b2 rfl) hc2_df0 (Or.inr (Or.inr hW0_pos)) hcaseB_guard hd
  · have hD0 : s5ItemsDF b_cur + s5ItemsDF c_in = 0 := hcase.resolve_left hfc_only
    push Not at hfc_only
    · have hb_nil : ∀ it ∈ b_cur, it.valid true ∧ it.ops = [] := fun it hit => by
        refine ⟨hb_all it hit, ?_⟩
        cases hops : it.ops with
        | nil => rfl
        | cons op rest =>
          exfalso
          have hpos : 1 ≤ s5OpDF op := s5_op_df_ge1 true it (hb_all it hit) op (by simp [hops])
          have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit)
          have : 1 ≤ it.dF := by simp [S5Item.dF, hops, s5OpsDF]; omega
          dsimp only [s5ItemsDF] at hD0; omega
      have hc_nil : ∀ it ∈ c_in, it.valid false ∧ it.ops = [] := fun it hit => by
        refine ⟨hc_all it hit, ?_⟩
        cases hops : it.ops with
        | nil => rfl
        | cons op rest =>
          exfalso
          have hpos : 1 ≤ s5OpDF op := s5_op_df_ge1 false it (hc_all it hit) op (by simp [hops])
          have hle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit)
          have : 1 ≤ it.dF := by simp [S5Item.dF, hops, s5OpsDF]; omega
          dsimp only [s5ItemsDF] at hD0; omega
      have hds_b0 : s5ItemsDS b_cur = 0 := by
        have : b_cur.map S5Item.ds = List.replicate M 0 := by
          apply List.ext_getElem (by simp [hblen]); intro i hi _; simp [S5Item.ds, (hb_nil _ (List.getElem_mem _)).2, s5OpsDS]
        simp [s5ItemsDS, this]
      have hds_c0 : s5ItemsDS c_in = 0 := by
        have : c_in.map S5Item.ds = List.replicate M 0 := by
          apply List.ext_getElem (by simp [hclen]); intro i hi _; simp [S5Item.ds, (hc_nil _ (List.getElem_mem _)).2, s5OpsDS]
        simp [s5ItemsDS, this]
      have hres := s5_originA1_D0_finish_gen (d := d) hM3 hp2 hpq hq3 hqt (by omega) hMpq hb1 hc1
        b_cur c_in hblen hclen hbpw hb_nil hb0 hcpw hc_nil hc0 (hnot33_D0 hD0)
        hsum1 hsum2 (by clear * - hsum_f hD0; omega) (by clear * - hd hds_b0 hds_c0; omega)
        (by rcases hfc_only with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h, by omega, by omega⟩))
      exact hres


private lemma s5_originA1_Dm2_run_b {d M p q t sr b₁ c₁ Wu : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hsrb : sr + 3 ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (b_cur[i]'(hblen.symm ▸ hi)).deg = 2 →
      2 * (b_cur[i]'(hblen.symm ▸ hi)).dF ≤ s5ItemsDF b_cur + 2)
    (hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0)
    (hcaseB_guard : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ∧
      0 < s5ItemsDF b_cur)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (u : Fin (M - 1))
    (hu_fail : (1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) + Wu > (t - M) + q - 1 ∧
        2 * Wu ≤ b₁ + c₁ + 2) ∨
      2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hu_big : 2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
      s5ItemsDF b_cur + s5ItemsDF c_in)
    (hsr_b : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (c_in[1]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM3)).deg ≤
          (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ∧
        (c_in[2]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM3)).deg ≤
          (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg))
    (hbu3 : 3 ≤ (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg)
    (hneed : ∀ d00' ds' de' eb0' ec0' (ebi' eci' : List ℕ)
      (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      d00' + ds' + de' ≤ sr →
      3 + d00' + de' + ec0' = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      2 + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      eb0' + ebi'.sum = c₁ → ec0' + eci'.sum = b₁ →
      (0 < d00' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
      3 + d00' + ds' + eb0' = (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      2 + ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      (M = 3 → 0 < d00' + ds' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
      1 + ((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) +
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_u : 2 * ((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) ≤
      s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hcost_u : 2 + ((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) ≤ (t - M) + q - 1)) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
    hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
  have hc2 : ∀ it ∈ c_in, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb_dom : ∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hc_dom : ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hsum_dF := s5e1_dF_head_add_le hM3
  have hsum_dF2 := s5e1_dF_pair_le hM3
  have hB_le : (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF ≤ s5ItemsDF b_cur :=
    hsum_dF b_cur hblen u
  have hC_le : (c_in[0]'(s5_lt0_len hclen hM3)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF ≤ s5ItemsDF c_in :=
    hsum_dF c_in hclen u
  have hsum_f' : p + q + t = (2 * M + 1) + (s5ItemsDF b_cur + s5ItemsDF c_in) + b₁ + c₁ := by clear * - hsum_f; omega
  rcases s5_hub_swap_b_resat_W0 b_cur c_in hM3 hb1 hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hsr_b u hbu3
      (by have h := List.pairwise_iff_getElem.mp hbpw_lex 0 (u.val + 1) (by omega) (by omega) (by omega); dsimp only [s5LexItems] at h; omega) with
    ⟨d00', ds', de', js', je', di', ebi', eci', eb0', ec0', hdil', hebl', hecl',
     hbswl, hbswms, hbsw0, hbswk, hbswo, hdt', hb0e', hc0e', hpt', hebt', hect', hne', hd00_W0', hxor_u', hM3_xor'⟩
  let b_sw := (b_cur.set 0 (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt))).set (u.val + 1) (b_cur[0]'(s5_lt0_len hblen hM3))
  have hbswl' : b_sw.length = M := hbswl
  have hms_w : s5ItemsWMs b_sw = s5ItemsWMs b_cur := by
    simpa only [s5ItemsWMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbswms
  have hms_be : s5ItemsBExt b_sw = s5ItemsBExt b_cur := by
    simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbswms
  have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt b_cur := by
    simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbswms
  have hms_df : s5ItemsDF b_sw = s5ItemsDF b_cur := by
    simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbswms
  have hms_ds : s5ItemsDS b_sw = s5ItemsDS b_cur := by
    simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbswms
  have hcb_sw : ∀ v : Fin (M - 1),
      1 + ((b_sw[v.val + 1]'(s5_lt_succ_len hbswl' v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) +
        (ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt)) ≤ (t - M) + q - 1 := fun v => by
    by_cases hvu : v = u
    · subst v; rw [hbswk]
      have hptu := hpt' u.val u.isLt
      exact hneed d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' (by clear * - hdt'; omega) hc0e' (by clear * - hptu; omega) hebt' hect' hxor_u'
        (by rw [hbsw0] at hb0e'; exact hb0e') (by rw [hbswk] at hptu; clear * - hptu; omega) (fun h3 hdp => hM3_xor' h3 hdp u.val u.isLt)
    · rw [hbswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
      have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
      have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
      have hebv := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := v.val) (hebl'.symm ▸ v.isLt))
      have hecv := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := v.val) (hecl'.symm ▸ v.isLt))
      exact s5_dm2_swap_v_ne hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f' hu_fail (by clear * - hbv hcv; omega) (by clear * - hebv hecv hebt' hect'; omega) (fun hM3_eq => by
        by_cases hdp : 0 < d00' + ds' + de'
        · rcases hM3_xor' hM3_eq hdp v.val v.isLt with hz | hz
          · left; clear * - hz hecv hect' hc1; omega
          · left; clear * - hz hebv hebt' hb1; omega
        · by_cases hlt : ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt) ≤ b₁ + c₁ - 1
          · exact Or.inl hlt
          · right
            have hptv := hpt' v.val v.isLt; have hptu := hpt' u.val u.isLt
            have hc_le : (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg := hc_dom _ (List.getElem_mem _)
            have hb_le : (b_sw[v.val + 1]'(s5_lt_succ_len hbswl' v.isLt)).deg ≤ (b_sw[u.val + 1]'(s5_lt_succ_len hbswl' u.isLt)).deg := by
              rw [hbswk, hbswo (v.val + 1) (by clear * - hblen; omega) (by omega) (fun h => hvu (Fin.ext (by omega)))]
              exact hb_dom _ (List.getElem_mem _)
            have hebu0 : ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 := by
              have h2s : ebi'[v.val]'(hebl'.symm ▸ v.isLt) + ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ ebi'.sum := by
                have hof : ebi' = List.ofFn (fun k : Fin (M - 1) => ebi'[k.val]'(hebl'.symm ▸ k.isLt)) := by
                  apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
                rw [congrArg List.sum hof, List.sum_ofFn]
                have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => ebi'[k.val]'(hebl'.symm ▸ k.isLt))
                  (Finset.subset_univ ({v, u} : Finset (Fin (M - 1))))
                rw [Finset.sum_pair hvu] at hle; exact hle
              clear * - h2s hlt hebv hecv hebt' hect'; omega
            have hdi_u : di'[u.val]'(hdil'.symm ▸ u.isLt) ≤ sr := by
              have := List.le_sum_of_mem (List.getElem_mem (l := di') (n := u.val) (hdil'.symm ▸ u.isLt)); clear * - this hdt'; omega
            have hd0' : d00' = 0 ∧ ds' = 0 ∧ de' = 0 := by clear * - hdp; omega
            rcases hd0' with ⟨hd00z, hdsz, hdez⟩
            simp only [hdsz, hdez, ite_self, add_zero] at hptv hptu
            dsimp only [b_sw] at hb_le
            clear * - hlt hebv hecv hebt' hect' hd00z hdsz hdez hptv hptu hc0e' hc_le hb_le hebu0 hdi_u hM3_eq hsrb hb1 hc1; omega)
  have h2D_sw : ∀ v : Fin (M - 1),
      2 * ((b_sw[v.val + 1]'(s5_lt_succ_len hbswl' v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) ≤
        s5ItemsDF b_sw + s5ItemsDF c_in + (b₁ + c₁) := fun v => by
    rw [hms_df]
    by_cases hvu : v = u
    · subst v; rw [hbswk]; exact h2D_u
    · rw [hbswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
      have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
      have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
      clear * - hbv hcv hu_big; omega
  have hres := s5_originA1_Dm2_from_alloc (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_sw c_in hbswl' hclen
    (fun it hit => hb_all it (Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit))) hc_all
    (fun it hit => h2_b it (Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit))) h2_c
    (Or.inr hc_dom) js' je' di' ebi' eci' hdil' hebl' hecl' hdt' hb0e' hc0e' hpt'
    hebt' hect' hne' (by rw [hms_df]; exact hsum_f) hcb_sw h2D_sw
    (fun _ _ v _ => by
      by_cases hvu : v = u
      · subst v; rw [hbswk]; exact hcost_u
      · rw [hbswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
        have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
        have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
        exact ⟨by clear * - hbv hcv hu_big hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega,
          fun h3 => by clear * - hbv hcv hu_big hsum_f hp2 hpq hq3 hqt hMt1 h3 hM3; omega⟩)
    (fun u0 v _ _ hc0_3 hbv2 _ hcu0 _ => by
      have hlex := List.pairwise_iff_getElem.mp hcpw_lex 0 (u0.val + 1) (by clear * - hclen hM3; omega) (by clear * - hclen; omega) (by omega)
      dsimp only [s5LexItems] at hlex
      have hb1_eq : b₁ = 1 := by clear * - hlex hc0_3 hcu0 hb1; omega
      have hcu_le_c0 : (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF ≤ (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
        clear * - hlex hc0_3 hcu0 hb1_eq; omega
      have hc0_sum := hsum_dF c_in hclen u0
      have h2b : 2 * (b_sw[v.val + 1]'(s5_lt_succ_len hbswl' v.isLt)).dF ≤ s5ItemsDF b_cur + 2 := by
        by_cases hik : v.val + 1 = u.val + 1
        · have hv_eq : v = u := Fin.ext (by omega)
          subst v; rw [hbswk] at hbv2; clear * - hbv2 hb0; omega
        · rw [hbswo (v.val + 1) (by clear * - hblen; omega) (by omega) hik] at hbv2 ⊢
          exact h2D_b2 (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) hbv2
      clear * - hcu_le_c0 hc0_sum h2b hb1_eq hsum_f hp2 hpq hq3 hqt hMt1 hM3 hc1; omega)
    hc2_df0 hd00_W0'
    (fun ⟨hb3s, hc3s, hsre, hb1e, hc1e⟩ => by
      have hb3o : ∀ it ∈ b_cur, it.deg = 3 := fun it hit => hb3s it (Multiset.mem_coe.mp (hbswms.symm ▸ Multiset.mem_coe.mpr hit))
      rcases hcaseB_guard ⟨hb3o, hc3s, hsre, hb1e, hc1e⟩ with ⟨h1, _, h3, _⟩
      exfalso
      have hBu_le := h3 _ (List.getElem_mem (n := u.val + 1) (by clear * - hblen; omega))
      have hCu0 : (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF = 0 := by simp [S5Item.dF, h1 _ (List.getElem_mem _), s5OpsDF]
      clear * - hBu_le hCu0 hB_le hu_big; omega)
    (by rw [hms_ds]; exact hd)
  rw [← hbswms]; exact hres


private lemma s5_originA1_Dm2_run_c {d M p q t sr b₁ c₁ Wu : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁)
    (h2D_b2 : ∀ i (hi : i < M), (b_cur[i]'(hblen.symm ▸ hi)).deg = 2 →
      2 * (b_cur[i]'(hblen.symm ▸ hi)).dF ≤ s5ItemsDF b_cur + 2)
    (hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0)
    (hcaseB_guard : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ∧
      0 < s5ItemsDF b_cur)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (u : Fin (M - 1))
    (hu_fail : (1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) + Wu > (t - M) + q - 1 ∧
        2 * Wu ≤ b₁ + c₁ + 2) ∨
      2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hu_big : 2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
      s5ItemsDF b_cur + s5ItemsDF c_in)
    (hsr_c : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (b_cur[1]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM3)).deg ≤
          (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ∧
        (b_cur[2]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM3)).deg ≤
          (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg))
    (hcu3 : 3 ≤ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg)
    (hneed : ∀ d00'' ds'' de'' eb0'' ec0'' (ebi'' eci'' : List ℕ)
      (hebl'' : ebi''.length = M - 1) (hecl'' : eci''.length = M - 1),
      d00'' + ds'' + de'' ≤ sr →
      3 + d00'' + ds'' + eb0'' = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      2 + ebi''[u.val]'(hebl''.symm ▸ u.isLt) ≤ (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      eb0'' + ebi''.sum = c₁ → ec0'' + eci''.sum = b₁ →
      (0 < d00'' + ds'' → ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 ∨ eci''[u.val]'(hecl''.symm ▸ u.isLt) = 0) →
      3 + d00'' + de'' + ec0'' = (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      2 + eci''[u.val]'(hecl''.symm ▸ u.isLt) ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      (M = 3 → 0 < d00'' + ds'' + de'' → ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 ∨ eci''[u.val]'(hecl''.symm ▸ u.isLt) = 0) →
      1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) +
        (ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_u : 2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ≤
      s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hcost_u : 2 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ≤ (t - M) + q - 1)) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
    hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
  have hc2 : ∀ it ∈ c_in, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb_dom : ∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hc_dom : ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hsum_dF := s5e1_dF_head_add_le hM3
  have hsum_dF2 := s5e1_dF_pair_le hM3
  have hB_le : (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF ≤ s5ItemsDF b_cur :=
    hsum_dF b_cur hblen u
  have hC_le : (c_in[0]'(s5_lt0_len hclen hM3)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF ≤ s5ItemsDF c_in :=
    hsum_dF c_in hclen u
  have hsum_f' : p + q + t = (2 * M + 1) + (s5ItemsDF b_cur + s5ItemsDF c_in) + b₁ + c₁ := by clear * - hsum_f; omega
  rcases s5_hub_swap_c_resat_W0 b_cur c_in hM3 hc1 hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hsr_c u hcu3
      (by have h := List.pairwise_iff_getElem.mp hcpw_lex 0 (u.val + 1) (by omega) (by omega) (by omega); dsimp only [s5LexItems] at h; omega) with
    ⟨d00'', ds'', de'', js'', je'', di'', ebi'', eci'', eb0'', ec0'', hdil'', hebl'', hecl'',
     hcswl, hcswms, hcsw0, hcswk, hcswo, hdt'', hb0e'', hc0e'', hpt'', hebt'', hect'', hne'', hd00_W0'', hxor_u'', hM3_xor''⟩
  let c_sw := (c_in.set 0 (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt))).set (u.val + 1) (c_in[0]'(s5_lt0_len hclen hM3))
  have hcswl' : c_sw.length = M := hcswl
  have hms_c : s5ItemsCMs c_sw = s5ItemsCMs c_in := by
    simpa only [s5ItemsCMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbc)) hcswms
  have hms_be : s5ItemsBExt c_sw = s5ItemsBExt c_in := by
    simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcswms
  have hms_ce : s5ItemsCExt c_sw = s5ItemsCExt c_in := by
    simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcswms
  have hms_df : s5ItemsDF c_sw = s5ItemsDF c_in := by
    simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcswms
  have hms_ds : s5ItemsDS c_sw = s5ItemsDS c_in := by
    simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcswms
  have hcb_sw : ∀ v : Fin (M - 1),
      1 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl' v.isLt)).dF) +
        (ebi''[v.val]'(hebl''.symm ▸ v.isLt) + eci''[v.val]'(hecl''.symm ▸ v.isLt)) ≤ (t - M) + q - 1 := fun v => by
    by_cases hvu : v = u
    · subst v; rw [hcswk]
      have hptu := hpt'' u.val u.isLt
      exact hneed d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' (by clear * - hdt''; omega) hb0e'' (by clear * - hptu; omega) hebt'' hect'' hxor_u''
        (by rw [hcsw0] at hc0e''; exact hc0e'') (by rw [hcswk] at hptu; clear * - hptu; omega) (fun h3 hdp => hM3_xor'' h3 hdp u.val u.isLt)
    · rw [hcswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
      have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
      have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
      have hebv := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := v.val) (hebl''.symm ▸ v.isLt))
      have hecv := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := v.val) (hecl''.symm ▸ v.isLt))
      exact s5_dm2_swap_v_ne hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f' hu_fail (by clear * - hbv hcv; omega) (by clear * - hebv hecv hebt'' hect''; omega) (fun hM3_eq => by
        by_cases hdp : 0 < d00'' + ds'' + de''
        · rcases hM3_xor'' hM3_eq hdp v.val v.isLt with hz | hz
          · left; clear * - hz hecv hect'' hc1; omega
          · left; clear * - hz hebv hebt'' hb1; omega
        · by_cases hlt : ebi''[v.val]'(hebl''.symm ▸ v.isLt) + eci''[v.val]'(hecl''.symm ▸ v.isLt) ≤ b₁ + c₁ - 1
          · exact Or.inl hlt
          · right
            have hptv := hpt'' v.val v.isLt; have hptu := hpt'' u.val u.isLt
            have hb_le : (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg := hb_dom _ (List.getElem_mem _)
            have hc_le : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl' v.isLt)).deg ≤ (c_sw[u.val + 1]'(s5_lt_succ_len hcswl' u.isLt)).deg := by
              rw [hcswk, hcswo (v.val + 1) (by clear * - hclen; omega) (by omega) (fun h => hvu (Fin.ext (by omega)))]
              exact hc_dom _ (List.getElem_mem _)
            have hecu0 : eci''[u.val]'(hecl''.symm ▸ u.isLt) = 0 := by
              have h2s : eci''[v.val]'(hecl''.symm ▸ v.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt) ≤ eci''.sum := by
                have hof : eci'' = List.ofFn (fun k : Fin (M - 1) => eci''[k.val]'(hecl''.symm ▸ k.isLt)) := by
                  apply List.ext_getElem (by simp [hecl'']); intro i hi _; simp
                rw [congrArg List.sum hof, List.sum_ofFn]
                have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => eci''[k.val]'(hecl''.symm ▸ k.isLt))
                  (Finset.subset_univ ({v, u} : Finset (Fin (M - 1))))
                rw [Finset.sum_pair hvu] at hle; exact hle
              clear * - h2s hlt hebv hecv hebt'' hect''; omega
            have hdi_u : di''[u.val]'(hdil''.symm ▸ u.isLt) ≤ sr := by
              have := List.le_sum_of_mem (List.getElem_mem (l := di'') (n := u.val) (hdil''.symm ▸ u.isLt)); clear * - this hdt''; omega
            have hd0'' : d00'' = 0 ∧ ds'' = 0 ∧ de'' = 0 := by clear * - hdp; omega
            rcases hd0'' with ⟨hd00z, hdsz, hdez⟩
            simp only [hdsz, hdez, ite_self, add_zero] at hptv hptu
            dsimp only [c_sw] at hc_le
            clear * - hlt hebv hecv hebt'' hect'' hd00z hdsz hdez hptv hptu hb0e'' hb_le hc_le hecu0 hdi_u hM3_eq hsrc hb1 hc1; omega)
  have h2D_sw : ∀ v : Fin (M - 1),
      2 * ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl' v.isLt)).dF) ≤
        s5ItemsDF b_cur + s5ItemsDF c_sw + (b₁ + c₁) := fun v => by
    rw [hms_df]
    by_cases hvu : v = u
    · subst v; rw [hcswk]; exact h2D_u
    · rw [hcswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
      have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
      have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
      clear * - hbv hcv hu_big; omega
  have hres := s5_originA1_Dm2_from_alloc (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_sw hblen hcswl'
    hb_all (fun it hit => hc_all it (Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)))
    h2_b (fun it hit => h2_c it (Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)))
    (Or.inl hb_dom) js'' je'' di'' ebi'' eci'' hdil'' hebl'' hecl'' hdt'' hb0e'' hc0e'' hpt''
    hebt'' hect'' hne'' (by rw [hms_df]; exact hsum_f) hcb_sw h2D_sw
    (fun _ _ v _ => by
      by_cases hvu : v = u
      · subst v; rw [hcswk]; exact hcost_u
      · rw [hcswo (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) (Nat.succ_ne_zero _) (fun h => hvu (Fin.ext (Nat.succ.inj h)))]
        have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hvu)
        have hcv := hsum_dF2 c_in hclen u v (Ne.symm hvu)
        exact ⟨by clear * - hbv hcv hu_big hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega,
          fun h3 => by clear * - hbv hcv hu_big hsum_f hp2 hpq hq3 hqt hMt1 h3 hM3; omega⟩)
    (fun u0 v hv_ne _ _ hbv2 _ hcu0 hc_le3 => by
      by_cases hu0u : u0 = u
      · subst u0; rw [hcswk]
        have hbv := hsum_dF2 b_cur hblen u v (Ne.symm hv_ne)
        exact s5_dm2_swap_v_ne hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f' hu_fail
          (by clear * - hbv hC_le; omega) (by clear * - hc1; omega) (fun _ => Or.inl (by clear * - hc1; omega))
      · have hu0_ne_k : u0.val + 1 ≠ u.val + 1 := fun h => hu0u (Fin.ext (Nat.succ.inj h))
        rw [hcswo (u0.val + 1) (Nat.add_lt_of_lt_sub u0.isLt) (Nat.succ_ne_zero _) hu0_ne_k] at hcu0 ⊢
        have hc0_le3 : (c_in[0]'(s5_lt0_len hclen hM3)).deg ≤ 3 := by
          have h := hc_le3 u (Ne.symm hu0u); rw [hcswk] at h; exact h
        have hlex := List.pairwise_iff_getElem.mp hcpw_lex 0 (u0.val + 1) (by clear * - hclen hM3; omega) (by clear * - hclen; omega) (Nat.succ_pos _)
        dsimp only [s5LexItems] at hlex
        have hb1_eq : b₁ = 1 := by clear * - hlex hc0_le3 hcu0 hb1; omega
        have hcu_le_c0 : (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF ≤ (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
          clear * - hlex hc0_le3 hcu0 hb1_eq; omega
        have hc0_sum : (c_in[0]'(s5_lt0_len hclen hM3)).dF + (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF ≤ s5ItemsDF c_in := hsum_dF c_in hclen u0
        have h2b := h2D_b2 (v.val + 1) (Nat.add_lt_of_lt_sub v.isLt) hbv2
        clear * - hcu_le_c0 hc0_sum h2b hb1_eq hsum_f hp2 hpq hq3 hqt hMt1 hM3 hc1; omega)
    (fun it hit => hc2_df0 it (Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit))) hd00_W0''
    (fun ⟨hb3s, hc3s, hsre, hb1e, hc1e⟩ => by
      have hc3o : ∀ it ∈ c_in, it.deg = 3 := fun it hit => hc3s it (Multiset.mem_coe.mp (hcswms.symm ▸ Multiset.mem_coe.mpr hit))
      rcases hcaseB_guard ⟨hb3s, hc3o, hsre, hb1e, hc1e⟩ with ⟨h1, _, h3, _⟩
      exfalso
      have hBu_le := h3 _ (List.getElem_mem (n := u.val + 1) (by clear * - hblen; omega))
      have hCu0 : (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF = 0 := by simp [S5Item.dF, h1 _ (List.getElem_mem _), s5OpsDF]
      clear * - hBu_le hCu0 hB_le hu_big; omega)
    (by rw [hms_ds]; exact hd)
  rw [← hcswms]; exact hres


private lemma s5_originA1_Dm2_swap_dispatch {d M p q t sr b₁ c₁ Wu : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (b_cur[i]'(hblen.symm ▸ hi)).deg = 2 →
      2 * (b_cur[i]'(hblen.symm ▸ hi)).dF ≤ s5ItemsDF b_cur + 2)
    (hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0)
    (hcaseB_guard : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF) ∧
      0 < s5ItemsDF b_cur)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in)
    (u : Fin (M - 1))
    (hu_fail : (1 + ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) + Wu > (t - M) + q - 1 ∧
        2 * Wu ≤ b₁ + c₁ + 2) ∨
      2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
        (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hu_big : 2 * ((b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF +
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF) >
      s5ItemsDF b_cur + s5ItemsDF c_in)
    (hsr_sw : sr ≤ s5DcapAll b_cur c_in ∨ M = 3)
    (hWu_b2 : (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg = 2 →
      ((c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg = 2 → Wu = 0) ∧
      (M = 3 → 2 * Wu ≤ b₁ + c₁) ∧ (M = 4 → 2 * Wu ≤ b₁ + c₁ + 1) ∧ Wu ≤ b₁)
    (hM3_deg_eq : M = 3 → 2 * Wu = b₁ + c₁ + 2 →
      (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg =
        (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ∧
      (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg =
        (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
    hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
    hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
  have hc2 : ∀ it ∈ c_in, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
  have hb_dom : ∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hc_dom : ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by omega)
  have hsum_dF := s5e1_dF_head_add_le hM3
  have hsr_b : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (c_in[1]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM3)).deg ≤
          (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ∧
        (c_in[2]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM3)).deg ≤
          (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg) :=
    ⟨hsr_sw, fun h3 => ⟨by clear * - hsrb h3; omega, by clear * - hsrc h3; omega, hc_dom _ (List.getElem_mem _), hc_dom _ (List.getElem_mem _)⟩⟩
  have hsr_c : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (b_cur[1]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) hM3)).deg ≤
          (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg ∧
        (b_cur[2]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hM3)).deg ≤
          (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg) :=
    ⟨hsr_sw, fun h3 => ⟨by clear * - hsrb h3; omega, by clear * - hsrc h3; omega, hb_dom _ (List.getElem_mem _), hb_dom _ (List.getElem_mem _)⟩⟩
  let Bu := (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF
  let B0 := (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF
  let Cu := (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).dF
  let C0_d := (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).dF
  have hB_le : B0 + Bu ≤ s5ItemsDF b_cur := hsum_dF b_cur hblen u
  have hC_le : C0_d + Cu ≤ s5ItemsDF c_in := hsum_dF c_in hclen u
  have hrun_b := s5_originA1_Dm2_run_b hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
    hbpw_lex hcpw_lex hb_all hb0 hc_all hc0 h2_b h2_c hsum1 hsum2 hsum_f hsrb h2D_b2 hc2_df0 hcaseB_guard hd u
    hu_fail hu_big hsr_b
  have hrun_c := s5_originA1_Dm2_run_c hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
    hbpw_lex hcpw_lex hb_all hb0 hc_all hc0 h2_b h2_c hsum1 hsum2 hsum_f hsrc h2D_b2 hc2_df0 hcaseB_guard hd u
    hu_fail hu_big hsr_c
  have hWb_max : ∀ d00' ds' de' eb0' ec0' (ebi' eci' : List ℕ)
      (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1), d00' + ds' + de' ≤ sr →
      3 + d00' + de' + ec0' = (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      2 + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      eb0' + ebi'.sum = c₁ → ec0' + eci'.sum = b₁ →
      (0 < d00' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
      2 * (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2) := by
    intro d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u'
    have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (hebl'.symm ▸ u.isLt))
    have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (hecl'.symm ▸ u.isLt))
    have hc_le : (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg ≤ (c_in[0]'(hclen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg :=
      hc_dom _ (List.getElem_mem _)
    by_cases hdp : 0 < d00' + de'
    · rcases hxor_u' hdp with hz | hz
      · apply le_max_of_le_right; clear * - hz hcle hsr_le hc0e' hpt_c hc_le hect' hsrc hM3; omega
      · apply le_max_of_le_left; clear * - hz hble hebt'; omega
    · apply le_max_of_le_left; clear * - hdp hble hcle hc0e' hpt_c hc_le hebt' hect'; omega
  have hWc_max : ∀ d00'' ds'' de'' eb0'' ec0'' (ebi'' eci'' : List ℕ)
      (hebl'' : ebi''.length = M - 1) (hecl'' : eci''.length = M - 1), d00'' + ds'' + de'' ≤ sr →
      3 + d00'' + ds'' + eb0'' = (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg →
      2 + ebi''[u.val]'(hebl''.symm ▸ u.isLt) ≤ (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg →
      eb0'' + ebi''.sum = c₁ → ec0'' + eci''.sum = b₁ →
      (0 < d00'' + ds'' → ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 ∨ eci''[u.val]'(hecl''.symm ▸ u.isLt) = 0) →
      2 * (ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt)) ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2) := by
    intro d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u''
    have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := u.val) (hebl''.symm ▸ u.isLt))
    have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (hecl''.symm ▸ u.isLt))
    have hb_le : (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg ≤ (b_cur[0]'(hblen.symm ▸ Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hM3)).deg :=
      hb_dom _ (List.getElem_mem _)
    by_cases hdp : 0 < d00'' + ds''
    · rcases hxor_u'' hdp with hz | hz
      · apply le_max_of_le_left; clear * - hz hcle hect''; omega
      · apply le_max_of_le_right; clear * - hz hble hsr_le hb0e'' hpt_b hb_le hebt'' hsrb hM3; omega
    · apply le_max_of_le_left; clear * - hdp hble hcle hb0e'' hpt_b hb_le hebt'' hect''; omega
  have hsum_f' : p + q + t = (2 * M + 1) + (s5ItemsDF b_cur + s5ItemsDF c_in) + b₁ + c₁ := by clear * - hsum_f; omega
  by_cases hbu2 : (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg = 2
  · have hB2_u := h2D_b2 (u.val + 1) (Nat.add_lt_of_lt_sub u.isLt) hbu2
    rcases hWu_b2 hbu2 with ⟨hWu0_of, hWu_M3, hWu_M4, hWu_leb1⟩
    have h3pq : 3 * (t + q) ≥ 2 * (p + q + t) := by clear * - hpq hqt; omega
    have hcu3 : 3 ≤ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg := by
      by_contra hlt
      have hc2u : (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg = 2 := by
        have := hc2 _ (List.getElem_mem (l := c_in) (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
        clear * - this hlt; omega
      have hCu0 : Cu = 0 := hc2_df0 _ (List.getElem_mem _) hc2u
      have hWu0 : Wu = 0 := hWu0_of hc2u
      rcases hu_fail with ⟨hgt, _⟩ | hbig
      · clear * - hgt hWu0 hB2_u hCu0 hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega
      · clear * - hbig hB2_u hCu0 hb1 hc1; omega
    have h2D_b2_u : 2 * (Bu + C0_d) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁) := by
      rcases hu_fail with ⟨hgt, hWu_le⟩ | hbig
      · by_cases hM3_eq : M = 3
        · have hWu := hWu_M3 hM3_eq
          clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3_eq; omega
        · by_cases hM4_eq : M = 4
          · have hWu := hWu_M4 hM4_eq
            clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM4_eq; omega
          · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
            clear * - hB2_u hB_le hC_le hgt hWu_le hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM5; omega
      · clear * - hB2_u hB_le hC_le hbig hu_big hb1 hc1; omega
    have hcost_b2_u : 2 + (Bu + C0_d) ≤ (t - M) + q - 1 ∧
        (3 ≤ b₁ + c₁ → 3 + (Bu + C0_d) ≤ (t - M) + q - 1) := by
      refine ⟨?_, fun h3 => ?_⟩
      · rcases hu_fail with ⟨hgt, hWu_le⟩ | hbig
        · by_cases hM3_eq : M = 3
          · have hWu := hWu_M3 hM3_eq
            clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3_eq; omega
          · by_cases hM4_eq : M = 4
            · have hWu := hWu_M4 hM4_eq
              clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM4_eq; omega
            · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
              clear * - hB2_u hB_le hC_le hgt hWu_le hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM5; omega
        · clear * - hB2_u hB_le hC_le hbig hu_big hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega
      · rcases hu_fail with ⟨hgt, hWu_le⟩ | hbig
        · by_cases hM3_eq : M = 3
          · have hWu := hWu_M3 hM3_eq
            clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 h3 hM3_eq; omega
          · by_cases hM4_eq : M = 4
            · have hWu := hWu_M4 hM4_eq
              clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 h3 hM4_eq; omega
            · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
              clear * - hB2_u hB_le hC_le hgt hWu_le hWu_leb1 hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 h3 hM5; omega
        · clear * - hB2_u hB_le hC_le hbig hu_big hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 h3 hM3; omega
    exact hrun_c hcu3 (fun _ _ _ _ _ ebi'' eci'' hebl'' hecl'' _ _ hpt_b _ hect'' _ _ _ _ => by
      have heb0' : ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 := by clear * - hpt_b hbu2; omega
      have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (hecl''.symm ▸ u.isLt))
      have hWc_le : ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt) ≤ b₁ := by
        clear * - heb0' hcle hect''; omega
      rcases hu_fail with ⟨hgt, hWu_le⟩ | hbig
      · by_cases hM3_eq : M = 3
        · have hWu := hWu_M3 hM3_eq
          clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hWc_le hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3_eq; omega
        · by_cases hM4_eq : M = 4
          · have hWu := hWu_M4 hM4_eq
            clear * - hB2_u hB_le hC_le hgt hWu hWu_leb1 hWc_le hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM4_eq; omega
          · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
            clear * - hB2_u hB_le hC_le hgt hWu_le hWu_leb1 hWc_le hu_big hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM5; omega
      · clear * - hB2_u hB_le hC_le hbig hWc_le hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega)
      h2D_b2_u hcost_b2_u
  · have hbu3 : 3 ≤ (b_cur[u.val + 1]'(hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg := by
      have := hb2 _ (List.getElem_mem (l := b_cur) (n := u.val + 1) (hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
      clear * - this hbu2; omega
    by_cases hcu2 : (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg = 2
    · have hCu0 : Cu = 0 := hc2_df0 _ (List.getElem_mem _) hcu2
      have h3pq : 3 * (t + q) ≥ 2 * (p + q + t) := by clear * - hpq hqt; omega
      exact hrun_b hbu3 (fun _ _ _ _ _ ebi' eci' hebl' hecl' _ _ hpt_c hebt' _ _ _ _ _ => by
        have hec0' : eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0 := by clear * - hpt_c hcu2; omega
        have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (hebl'.symm ▸ u.isLt))
        have hWb_le : ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ c₁ := by
          clear * - hec0' hble hebt'; omega
        rcases hu_fail with ⟨hgt, hWu_le⟩ | hbig
        · clear * - hB_le hCu0 hgt hWu_le hWb_le hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega
        · clear * - hB_le hCu0 hbig hWb_le hsum_f h3pq hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega)
        (by clear * - hB_le hCu0 hu_big hb1 hc1; omega)
        ⟨by clear * - hB_le hCu0 hu_big hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega,
         fun h3 => by clear * - hB_le hCu0 hu_big hsum_f hp2 hpq hq3 hqt hMt1 h3 hM3; omega⟩
    · have hcu3 : 3 ≤ (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg := by
        have := hc2 _ (List.getElem_mem (l := c_in) (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
        clear * - this hcu2; omega
      let Wb_cap := if M = 3 ∧ 2 * Wu = b₁ + c₁ + 2 then (b₁ + c₁ + 2) / 2
        else (max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2)) / 2
      let Wc_cap := if M = 3 ∧ 2 * Wu = b₁ + c₁ + 2 then (b₁ + c₁ + 2) / 2
        else (max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2)) / 2
      have hWb_cap_ge2 : 2 ≤ Wb_cap := by dsimp only [Wb_cap]; split_ifs <;> (clear * - hb1 hc1; omega)
      have hWc_cap_ge2 : 2 ≤ Wc_cap := by dsimp only [Wc_cap]; split_ifs <;> (clear * - hb1 hc1; omega)
      by_cases hb_fits : 1 + (B0 + Cu) + Wb_cap ≤ (t - M) + q - 1 ∧
          2 * (B0 + Cu) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁)
      · exact hrun_b hbu3 (fun d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u' hb0e' hpt_b hM3_x => by
          by_cases ht3 : M = 3 ∧ 2 * Wu = b₁ + c₁ + 2
          · have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (hebl'.symm ▸ u.isLt))
            have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (hecl'.symm ▸ u.isLt))
            have hdeq := hM3_deg_eq ht3.1 ht3.2
            have h2le : 2 * (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
              by_cases hdp : 0 < d00' + ds' + de'
              · rcases hM3_x ht3.1 hdp with hz | hz
                · clear * - hz hcle hsr_le hc0e' hpt_c hdeq hect' hsrc ht3; omega
                · clear * - hz hble hsr_le hb0e' hpt_b hdeq hebt' hsrb ht3; omega
              · clear * - hdp hble hcle hb0e' hc0e' hpt_b hpt_c hdeq hebt' hect'; omega
            dsimp only [Wb_cap] at hb_fits; rw [if_pos ht3] at hb_fits; clear * - hb_fits h2le; omega
          · have hM := hWb_max d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u'
            dsimp only [Wb_cap] at hb_fits; rw [if_neg ht3] at hb_fits; clear * - hb_fits hM; omega)
          hb_fits.2
          ⟨by clear * - hb_fits hWb_cap_ge2; omega, fun _ => by clear * - hb_fits hWb_cap_ge2; omega⟩
      · have hc_both : 1 + (Bu + C0_d) + Wc_cap ≤ (t - M) + q - 1 ∧
            2 * (Bu + C0_d) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁) := by
          by_cases hb_f : 1 + (B0 + Cu) + Wb_cap ≤ (t - M) + q - 1
          · have h2D_gt : ¬ (2 * (B0 + Cu) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁)) := fun h => hb_fits ⟨hb_f, h⟩
            have hWc_ub : 2 * Wc_cap ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2) := by
              dsimp only [Wc_cap]; split_ifs with ht3
              · apply le_max_of_le_left; clear * - hb1 hc1; omega
              · exact Nat.mul_div_le _ 2
            exact ⟨by clear * - h2D_gt hWc_ub hB_le hC_le hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega,
              by clear * - h2D_gt hB_le hC_le; omega⟩
          · have hWb_ub : 2 * Wb_cap ≤ max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2) := by
              dsimp only [Wb_cap]; split_ifs with ht3
              · apply le_max_of_le_left; clear * - hb1 hc1; omega
              · exact Nat.mul_div_le _ 2
            have hWc_ub : 2 * Wc_cap ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2) := by
              dsimp only [Wc_cap]; split_ifs with ht3
              · apply le_max_of_le_left; clear * - hb1 hc1; omega
              · exact Nat.mul_div_le _ 2
            have hor := s5_dm2_swap_u_or hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hsum_f' rfl hB_le hC_le hu_fail
              hWb_ub hWc_ub
              (fun h3 htight => by
                simp only [Wb_cap, Wc_cap, h3, htight, and_self, ↓reduceIte]
                exact Nat.mul_div_le _ 2)
            exact ⟨hor.resolve_left hb_f, by clear * - hb_f hWb_ub hB_le hC_le hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega⟩
        exact hrun_c hcu3 (fun d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u'' hc0e'' hpt_c hM3_x => by
          by_cases ht3 : M = 3 ∧ 2 * Wu = b₁ + c₁ + 2
          · have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := u.val) (hebl''.symm ▸ u.isLt))
            have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (hecl''.symm ▸ u.isLt))
            have hdeq := hM3_deg_eq ht3.1 ht3.2
            have h2le : 2 * (ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
              by_cases hdp : 0 < d00'' + ds'' + de''
              · rcases hM3_x ht3.1 hdp with hz | hz
                · clear * - hz hcle hsr_le hc0e'' hpt_c hdeq hect'' hsrc ht3; omega
                · clear * - hz hble hsr_le hb0e'' hpt_b hdeq hebt'' hsrb ht3; omega
              · clear * - hdp hble hcle hb0e'' hc0e'' hpt_b hpt_c hdeq hebt'' hect''; omega
            dsimp only [Wc_cap] at hc_both; rw [if_pos ht3] at hc_both; clear * - hc_both h2le; omega
          · have hM := hWc_max d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u''
            dsimp only [Wc_cap] at hc_both; rw [if_neg ht3] at hc_both; clear * - hc_both hM; omega)
          hc_both.2
          ⟨by clear * - hc_both hWc_cap_ge2; omega, fun _ => by clear * - hc_both hWc_cap_ge2; omega⟩


private lemma s5_originA1_Dm2_finish {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hbpw_lex : List.Pairwise s5LexItems b_cur) (hcpw_lex : List.Pairwise s5LexItems c_in)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg)
    (hc_all : ∀ it ∈ c_in, it.valid false) (hc0 : 3 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (b_cur[i]'(by omega)).deg = 2 →
      2 * (b_cur[i]'(by omega)).dF ≤ s5ItemsDF b_cur + 2)
    (hc2_df0 : ∀ it ∈ c_in, it.deg = 2 → it.dF = 0)
    (hnot33_D0 : s5ItemsDF b_cur + s5ItemsDF c_in = 0 →
      ¬ ((b_cur[0]'(s5_lt0_len hblen hM3)).deg = 3 ∧ (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3))
    (hcaseB_guard : (∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧
      sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1 →
      (∀ it ∈ c_in, it.ops = []) ∧
      (∀ it ∈ b_cur, ∀ op ∈ it.ops, ∃ y k, op = S5Op.partC y k) ∧
      (∀ it ∈ b_cur, it.dF ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF) ∧
      0 < s5ItemsDF b_cur)
    (hsr : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∨
      (sr ≤ s5FullCap b_cur c_in ∧
        (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in ∨
          (b_cur[0]'(s5_lt0_len hblen hM3)).deg + (c_in[0]'(s5_lt0_len hclen hM3)).deg - 6 >
            2 * (sr - s5DcapInt b_cur c_in) -
              (min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
                (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.2.deg - x.1.deg)).foldr max 0) +
               min ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3)
                (((b_cur.tail.zip c_in.tail).map (fun x : S5Item × S5Item => x.1.deg - x.2.deg)).foldr max 0))) ∧
        (∀ u : Fin (M - 1),
          2 * ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) ≤
            s5ItemsDF b_cur + s5ItemsDF c_in)))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  by_cases hcase : ¬ (sr ≤ s5DcapInt b_cur c_in + s5EndCap b_cur c_in ∨ sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∨
      s5ItemsDF b_cur + s5ItemsDF c_in = 0
  · exact s5_originA1_Dm2_fc_or_D0 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
      hbpw_lex hcpw_lex hb_all hb0 hc_all hc0 h2_b h2_c hsum1 hsum2 hsum_f hsrc hsrb h2D_b2
      hc2_df0 hnot33_D0 hcaseB_guard hsr hd hcase
  · push Not at hcase
    rcases hcase with ⟨hfc_only, hD0⟩
    have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) b_cur :=
      hbpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) c_in :=
      hcpw_lex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg := fun it hit => (hb_all it hit).1
    have hc2 : ∀ it ∈ c_in, 2 ≤ it.deg := fun it hit => (hc_all it hit).1
    have hb_dom : ∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).deg := fun it hit => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      cases i with
      | zero => exact le_rfl
      | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by omega)
    have hc_dom : ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg := fun it hit => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      cases i with
      | zero => exact le_rfl
      | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by omega)
    have hswap_v_lex_c : ∀ (b_in : List S5Item) (hbin : b_in.length = M)
        (h2D_in : ∀ i (hi : i < M), (b_in[i]'(by omega)).deg = 2 → 2 * (b_in[i]'(by omega)).dF ≤ s5ItemsDF b_in + 2)
        (hdf_in : s5ItemsDF b_in = s5ItemsDF b_cur),
        ∀ (u0 v : Fin (M - 1)), v ≠ u0 →
          (b_in[0]'(s5_lt0_len hbin hM3)).deg = 3 →
          (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3 →
          (b_in[v.val + 1]'(s5_lt_succ_len hbin v.isLt)).deg = 2 →
          (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg = 2 →
          (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).deg = 2 + b₁ →
          (∀ w : Fin (M - 1), w ≠ u0 → (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).deg ≤ 3) →
          1 + ((b_in[v.val + 1]'(s5_lt_succ_len hbin v.isLt)).dF +
            (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF) + b₁ ≤ (t - M) + q - 1 := by
      intro b_in hbin h2D_in hdf_in u0 v _ _ hc0_3 hbv2 _ hcu0 _
      have hlex := List.pairwise_iff_getElem.mp hcpw_lex 0 (u0.val + 1) (by omega) (by omega) (by omega)
      dsimp only [s5LexItems] at hlex
      have hb1_eq : b₁ = 1 := by clear * - hlex hc0_3 hcu0 hb1; omega
      have hcu_le_c0 : (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF ≤ (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
        clear * - hlex hc0_3 hcu0 hb1_eq; omega
      have hc0_sum : (c_in[0]'(s5_lt0_len hclen hM3)).dF + (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF ≤ s5ItemsDF c_in :=
        s5e1_dF_head_add_le hM3 c_in hclen u0
      have h2b := h2D_in (v.val + 1) (by omega) hbv2
      clear * - hcu_le_c0 hc0_sum h2b hdf_in hb1_eq hsum_f hp2 hpq hq3 hqt hMt1 hM3 hc1; omega
    · rcases s5_diag_originA1_dom b_cur c_in hM3 hblen hclen hbpw hb2 hb0 hcpw hc2 hc0 hsum1 hsum2
        (by rcases hfc_only with h | h | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h, by omega, by omega⟩)) with
        ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
         hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, hdom_d00, hW_le2, _⟩
      have hd00_W0 : d00 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0 := by
        by_cases h0 : d00 = 0; · exact Or.inl h0
        right; right
        by_contra hW0z
        have hsum_e : ebi.sum + eci.sum = 0 := by
          have h1 : ebi.sum = 0 := List.sum_eq_zero (fun x hx => by
            rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            have := hdom_d00 (by omega) i (by omega); omega)
          have h2 : eci.sum = 0 := List.sum_eq_zero (fun x hx => by
            rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
            have := hdom_d00 (by omega) i (by omega); omega)
          omega
        clear * - hsum_e hebt hect hW0z hb1 hc1; omega
      by_cases hid_ok : (∀ u : Fin (M - 1),
          1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
            (ebi[u.val]'(by omega) + eci[u.val]'(by omega)) ≤ (t - M) + q - 1) ∧
          (∀ u : Fin (M - 1),
            2 * ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) ≤
              s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
      · exact s5_originA1_Dm2_from_alloc hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
          hb_all hc_all h2_b h2_c (Or.inl hb_dom) js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt
          hebt hect hne hsum_f hid_ok.1 hid_ok.2
          (fun hW0z ⟨u0, hu0_uniq⟩ v _ => by
            have hsum_only : ∀ (L : List ℕ) (hL : L.length = M - 1),
                (∀ w : Fin (M - 1), w ≠ u0 → L[w.val]'(by omega) = 0) → L.sum = L[u0.val]'(by omega) := fun L hL hz => by
              have hof : L = List.ofFn (fun x : Fin (M - 1) => L[x.val]'(by omega)) := by
                apply List.ext_getElem (by simp [hL]); intro i hi _; simp
              rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
              simp [Finset.sum_eq_zero (fun w hw => hz w (Finset.ne_of_mem_erase hw))]
            have hebu : ebi.sum = ebi[u0.val]'(by omega) := hsum_only ebi hebl (fun w hw => by have := hu0_uniq w hw; omega)
            have hecu : eci.sum = eci[u0.val]'(by omega) := hsum_only eci hecl (fun w hw => by have := hu0_uniq w hw; omega)
            have hle2 := hW_le2 u0.val u0.isLt
            have hE2 : b₁ + c₁ = 2 := by clear * - hebu hecu hle2 hebt hect hW0z hb1 hc1; omega
            have h2 := hid_ok.2 v
            exact ⟨by clear * - h2 hE2 hsum_f hp2 hpq hq3 hqt hMt1 hM3; omega, fun h3 => by omega⟩)
          (hswap_v_lex_c b_cur hblen h2D_b2 rfl) hc2_df0 hd00_W0 hcaseB_guard hd
      · have hbad_ex : ∃ u : Fin (M - 1),
            1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
              (ebi[u.val]'(by omega) + eci[u.val]'(by omega)) > (t - M) + q - 1 ∨
            2 * ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) >
              s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁) := by
          by_contra h; push Not at h
          exact hid_ok ⟨fun u => (h u).1, fun u => (h u).2⟩
        rcases hbad_ex with ⟨u, hu_fail_raw⟩
        have hWu_le : 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
          have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (hebl.symm ▸ u.isLt))
          have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (hecl.symm ▸ u.isLt))
          have h3 := hW_le2 u.val u.isLt; clear * - h1 h2 h3 hebt hect; omega
        have hu_fail : (1 + ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
              (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) > (t - M) + q - 1 ∧
              2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2) ∨
            2 * ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) >
              s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁) :=
          hu_fail_raw.imp (fun h => ⟨h, hWu_le⟩) id
        have hu_big : 2 * ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) >
            s5ItemsDF b_cur + s5ItemsDF c_in := by
          rcases hu_fail with ⟨hgt, hWu⟩ | hbig
          · by_cases hq4 : 4 ≤ q
            · clear * - hgt hWu hsum_f hp2 hpq hq4 hqt hMt1 hM3; omega
            · by_cases ht5 : 5 ≤ t
              · clear * - hgt hWu hsum_f hp2 hpq hq3 ht5 hMt1 hM3; omega
              · have hD_le1 : s5ItemsDF b_cur + s5ItemsDF c_in ≤ 1 := by clear * - hsum_f hp2 hpq hq3 hq4 ht5 hMt1 hM3 hb1 hc1; omega
                have hW_le2' : ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ 2 := by
                  have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (hebl.symm ▸ u.isLt))
                  have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (hecl.symm ▸ u.isLt))
                  clear * - h1 h2 hebt hect hsum_f hp2 hpq hq3 hq4 ht5 hMt1 hM3 hD0; omega
                clear * - hgt hD_le1 hW_le2' hq3 hq4 ht5 hMt1 hM3; omega
          · clear * - hbig hb1 hc1; omega
        have hsr_sw : sr ≤ s5DcapAll b_cur c_in ∨ M = 3 := by
          rcases hsr with h | ⟨_, _, hall2⟩
          · exact h
          · exfalso; have h2 := hall2 u; clear * - h2 hu_big; omega
        exact s5_originA1_Dm2_swap_dispatch hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
          hbpw_lex hcpw_lex hb_all hb0 hc_all hc0 h2_b h2_c hsum1 hsum2 hsum_f hsrc hsrb h2D_b2 hc2_df0
          hcaseB_guard hd u hu_fail hu_big hsr_sw
          (fun hbu2 => by
            have hptu := hpt u.val u.isLt
            have hebi_u0 : ebi[u.val]'(hebl.symm ▸ u.isLt) = 0 := by clear * - hptu hbu2; omega
            have h1 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (hecl.symm ▸ u.isLt))
            have hc_le := hc_dom _ (List.getElem_mem (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
            have hde_pos : d00 = 0 → 0 < de →
                je ≠ u ∧ je.val < u.val ∧
                (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg ≤
                  (c_in[je.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub je.isLt)).deg ∧
                (if je.val = js.val then ds else 0) = 0 ∧
                eci[je.val]'(hecl.symm ▸ je.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ eci.sum := by
              intro _ hde
              have hje_ne_u : je ≠ u := fun h => by subst h; simp only [↓reduceIte] at hptu; clear * - hptu hbu2 hde; omega
              have hptje := hpt je.val je.isLt; simp only [↓reduceIte] at hptje
              have hje_lt_u : je.val < u.val := by
                by_contra hle
                have hge := list_pairwise_ge_getElem hbpw (i := u.val + 1) (j := je.val + 1)
                  (by have : u.val ≠ je.val := fun h => hje_ne_u (Fin.ext h.symm); clear * - hle this; omega)
                  (hblen.symm ▸ Nat.add_lt_of_lt_sub je.isLt)
                clear * - hge hptje hbu2 hde; omega
              have hc_u_le_je : (c_in[u.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)).deg ≤
                  (c_in[je.val + 1]'(hclen.symm ▸ Nat.add_lt_of_lt_sub je.isLt)).deg :=
                list_pairwise_ge_getElem hcpw (i := je.val + 1) (j := u.val + 1)
                  (by clear * - hje_lt_u; omega) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt)
              have hje_ds0 : (if je.val = js.val then ds else 0) = 0 := by
                by_cases hds0 : ds = 0
                · simp [hds0]
                · have hne' := hne (by clear * - hds0; omega) hde
                  rw [if_neg (fun h => hne' (Fin.ext h.symm))]
              have heci_pair : eci[je.val]'(hecl.symm ▸ je.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ eci.sum := by
                have hof : eci = List.ofFn (fun k : Fin (M - 1) => eci[k.val]'(hecl.symm ▸ k.isLt)) := by
                  apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
                rw [congrArg List.sum hof, List.sum_ofFn]
                have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => eci[k.val]'(hecl.symm ▸ k.isLt))
                  (Finset.subset_univ ({je, u} : Finset (Fin (M - 1))))
                rw [Finset.sum_pair hje_ne_u] at hle; exact hle
              exact ⟨hje_ne_u, hje_lt_u, hc_u_le_je, hje_ds0, heci_pair⟩
            refine ⟨fun hcu2 => by clear * - hptu hbu2 hcu2; omega, fun hM3_eq => ?_, fun hM4_eq => ?_, by clear * - hebi_u0 h1 hect; omega⟩
            · by_cases hd00_p : 0 < d00
              · have h2 := hdom_d00 hd00_p u.val u.isLt; clear * - h1 h2 hebi_u0 hebt hect; omega
              · have hd00 : d00 = 0 := by clear * - hd00_p; omega
                by_cases hde_p : 0 < de
                · rcases hde_pos hd00 hde_p with ⟨hje_ne_u, _, hc_u_le_je, hje_ds0, heci_pair⟩
                  have hptje := hpt je.val je.isLt; simp only [↓reduceIte] at hptje; rw [hje_ds0] at hptje
                  have hb_je_le := hb_dom _ (List.getElem_mem (l := b_cur) (n := je.val + 1) (hblen.symm ▸ Nat.add_lt_of_lt_sub je.isLt))
                  have hu_ds : (if u.val = js.val then ds else 0) = ds := by
                    by_cases hds0 : ds = 0
                    · simp [hds0]
                    · have hne' := hne (by clear * - hds0; omega) hde_p
                      rw [if_pos (by have h1u := u.isLt; have h2j := je.isLt; have h3s := js.isLt; have h4 : js.val ≠ je.val := fun h => hne' (Fin.ext h); have h5 : je.val ≠ u.val := fun h => hje_ne_u (Fin.ext h); clear * - hM3_eq h1u h2j h3s h4 h5; omega)]
                  rw [hu_ds] at hptu
                  clear * - hd00 hde_p hbu2 hebi_u0 hptu hptje hb0e hc0e hb_je_le hc_le hc_u_le_je heci_pair hebt hect hb1 hc1; omega
                · have hde0 : de = 0 := by clear * - hde_p; omega
                  simp only [hd00, hde0, ite_self, add_zero] at hptu hc0e
                  clear * - h1 hebi_u0 hect hptu hc0e hc_le hb1 hc1; omega
            · by_cases hd00_p : 0 < d00
              · have h2 := hdom_d00 hd00_p u.val u.isLt; clear * - h1 h2 hebi_u0 hebt hect; omega
              · have hd00 : d00 = 0 := by clear * - hd00_p; omega
                by_cases hde_p : 0 < de
                · rcases hde_pos hd00 hde_p with ⟨_, _, hc_u_le_je, hje_ds0, heci_pair⟩
                  have hptje := hpt je.val je.isLt; simp only [↓reduceIte] at hptje; rw [hje_ds0] at hptje
                  have hW2 := hW_le2 u.val u.isLt
                  have hdi_je := List.le_sum_of_mem (List.getElem_mem (l := di) (n := je.val) (hdil.symm ▸ je.isLt))
                  clear * - hd00 hde_p hbu2 hebi_u0 hptu hptje hc0e hc_le hc_u_le_je heci_pair hdi_je hW2 hdt hebt hect hsrc hM4_eq hb1 hc1; omega
                · have hde0 : de = 0 := by clear * - hde_p; omega
                  simp only [hd00, hde0, ite_self, add_zero] at hptu hc0e
                  clear * - h1 hebi_u0 hect hptu hc0e hc_le hb1 hc1; omega)
          (fun hM3_eq htight => by
            have hptu := hpt u.val u.isLt
            have hW2 := hW_le2 u.val u.isLt
            have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (hebl.symm ▸ u.isLt))
            have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (hecl.symm ▸ u.isLt))
            have hd00 : d00 = 0 := by
              by_contra hne0
              have hdom := hdom_d00 (by clear * - hne0; omega) u.val u.isLt
              clear * - hdom h1 h2 hebt hect htight; omega
            have hb_le := hb_dom _ (List.getElem_mem (l := b_cur) (n := u.val + 1) (hblen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
            have hc_le := hc_dom _ (List.getElem_mem (l := c_in) (n := u.val + 1) (hclen.symm ▸ Nat.add_lt_of_lt_sub u.isLt))
            have hdsde0 : ds = 0 ∧ de = 0 := by
              by_contra hne0
              rcases hxor (by clear * - hne0; omega) u.val u.isLt with hz | hz
              · clear * - hd00 hz hW2 h1 h2 hebt hect htight hptu hc0e hc_le hdt hsrc hM3_eq; omega
              · clear * - hd00 hz hW2 h1 h2 hebt hect htight hptu hb0e hb_le hdt hsrb hM3_eq; omega
            rcases hdsde0 with ⟨hds0, hde0⟩
            simp only [hd00, hds0, hde0, ite_self, add_zero] at hptu hb0e hc0e
            exact ⟨by clear * - hW2 h1 h2 hebt hect htight hptu hb0e hc0e hb_le hc_le; omega,
              by clear * - hW2 h1 h2 hebt hect htight hptu hb0e hc0e hb_le hc_le; omega⟩)



private lemma s5_F3A_dm2_W0z_sym {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hhead_dom : (∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg) ∨
      (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg))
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
    (hW0z : eb0 + ec0 = 0)
    (hu0_ex : ∃ u0 : Fin (M - 1), ∀ v : Fin (M - 1), v ≠ u0 →
      eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_u1z : ∀ v : Fin (M - 1),
      (3 ≤ (b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).deg ∨
        3 ≤ (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).deg ∨
        (0 < d_00 ∧ 4 ≤ M ∧
          (((b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).ops ++ (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length = 0)) →
      2 * ((b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).dF) ≤
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hcost_add : ∀ v : Fin (M - 1), eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 →
      (3 ≤ (b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).deg ∨
        3 ≤ (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).deg) →
      2 + ((b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).dF) ≤ (t - M) + q - 1))
    (hswap_b_ok : ∀ (u0 v : Fin (M - 1)), v ≠ u0 →
      (b_cur[0]'(s5_lt0 hblen hM3)).deg = 3 →
      (c_in[0]'(s5_lt0 hclen hM3)).deg = 3 →
      (b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).deg = 2 →
      (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).deg = 2 →
      (b_cur[u0.val + 1]'(s5_succ_lt hblen u0.isLt)).deg = 2 + c₁ →
      (∀ w : Fin (M - 1), w ≠ u0 → (b_cur[w.val + 1]'(s5_succ_lt hblen w.isLt)).deg ≤ 3) →
      1 + ((b_cur[u0.val + 1]'(s5_succ_lt hblen u0.isLt)).dF +
        (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).dF) + c₁ ≤ (t - M) + q - 1)
    (hswap_c_ok : ∀ (u0 v : Fin (M - 1)), v ≠ u0 →
      (b_cur[0]'(s5_lt0 hblen hM3)).deg = 3 →
      (c_in[0]'(s5_lt0 hclen hM3)).deg = 3 →
      (b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).deg = 2 →
      (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).deg = 2 →
      (c_in[u0.val + 1]'(s5_succ_lt hclen u0.isLt)).deg = 2 + b₁ →
      (∀ w : Fin (M - 1), w ≠ u0 → (c_in[w.val + 1]'(s5_succ_lt hclen w.isLt)).deg ≤ 3) →
      1 + ((b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).dF +
        (c_in[u0.val + 1]'(s5_succ_lt hclen u0.isLt)).dF) + b₁ ≤ (t - M) + q - 1)
    (hna3 : ¬ ((∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  rcases hu0_ex with ⟨u0, hu0_uniq⟩
  have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
      (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
    intro L; induction L with
    | nil => intro _ h; simp at h
    | cons a r ih =>
      intro idx hidx val; cases idx with
      | zero => simp; omega
      | succ k =>
        have h := ih k (by simp at hidx; clear * - hidx; omega) val
        simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
  have hsum_only : ∀ (L : List ℕ) (hL : L.length = M - 1) (k : Fin (M - 1)),
      (∀ v : Fin (M - 1), v ≠ k → L[v.val]'(by clear * - v hL; omega) = 0) → L.sum = L[k.val]'(by clear * - k hL; omega) := by
    intro L hL k hz
    have hof : L = List.ofFn (fun u : Fin (M - 1) => L[u.val]'(by clear * - u hL; omega)) := by
      apply List.ext_getElem (by simp [hL]); intro i hi _; simp
    have hsum_of : L.sum = (List.ofFn (fun u : Fin (M - 1) => L[u.val]'(by clear * - u hL; omega))).sum :=
      congrArg List.sum hof
    rw [hsum_of, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have h0 : ∑ u ∈ Finset.univ.erase k, L[u.val]'(by clear * - u hL; omega) = 0 :=
      Finset.sum_eq_zero (fun u hu => hz u (Finset.ne_of_mem_erase hu))
    simp [h0]
  have heb_u0 : eb_int[u0.val]'(hebl.symm ▸ u0.isLt) = c₁ := by
    have hs := hsum_only eb_int hebl u0 (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
    clear * - hs heb_tot hW0z; omega
  have hec_u0 : ec_int[u0.val]'(hecl.symm ▸ u0.isLt) = b₁ := by
    have hs := hsum_only ec_int hecl u0 (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
    clear * - hs hec_tot hW0z; omega
  by_cases hd00_pos : 0 < d_00
  · let di' := d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
    let ebi' := eb_int.set u0.val (c₁ - 1)
    let eci' := ec_int.set u0.val (b₁ - 1)
    have hdi_s := hsum_set d_int u0.val (by clear * - u0 hdil; omega) (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
    have hebi_s := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) (c₁ - 1)
    have heci_s := hsum_set ec_int u0.val (by clear * - u0 hecl; omega) (b₁ - 1)
    exact s5_originA1_Dm2_core (d_00 := d_00 - 1) (eb0 := 1) (ec0 := 1)
      hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
      hb_all hc_all h2_b h2_c js je di' ebi' eci' (by simp [di', hdil]) (by simp [ebi', hebl]) (by simp [eci', hecl])
      (by dsimp only [di']; clear * - hd_tot hdi_s hd00_pos; omega)
      (by clear * - hb0_eq hd00_pos hW0z; omega) (by clear * - hc0_eq hd00_pos hW0z; omega)
      (fun i hi => by
        have h := hpt i hi
        by_cases hiu : i = u0.val
        · subst hiu; simp only [di', ebi', eci', List.getElem_set_self]
          clear * - h heb_u0 hec_u0 hb1 hc1; omega
        · simp only [di', ebi', eci', List.getElem_set_ne (Ne.symm hiu)]; exact h)
      (by dsimp only [ebi']; clear * - heb_tot hebi_s heb_u0 hW0z hc1; omega)
      (by dsimp only [eci']; clear * - hec_tot heci_s hec_u0 hW0z hb1; omega) hjs_ne hsum_f
      (fun u => by
        have h := hcost_leB u
        by_cases hu : u = u0
        · subst hu; simp only [ebi', eci', List.getElem_set_self]
          clear * - h heb_u0 hec_u0 hb1 hc1; omega
        · have hne : u.val ≠ u0.val := fun he => hu (Fin.ext he)
          simp only [ebi', eci', List.getElem_set_ne (Ne.symm hne)]; exact h)
      (Or.inl (by omega))
      (by by_cases hM3e : M = 3
          · exact Or.inr (Or.inl hM3e)
          · exact Or.inr (Or.inr ⟨fun v hv_z => h2D_u1z v (Or.inr (Or.inr ⟨hd00_pos, by clear * - hM3 hM3e; omega, by clear * - hv_z; omega⟩)), Or.inl (by omega)⟩)) hd
  · have hd00_z : d_00 = 0 := by clear * - hd00_pos; omega
    by_cases hds_pos : 0 < d_start
    · let di' := d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
      let ebi' := eb_int.set u0.val (c₁ - 1)
      let eci' := if js = u0 then ec_int else (ec_int.set u0.val (b₁ - 1)).set js.val 1
      have hdi_s := hsum_set d_int u0.val (by clear * - u0 hdil; omega) (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
      have hebi_s := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) (c₁ - 1)
      have heci_l : eci'.length = M - 1 := by dsimp only [eci']; split_ifs <;> simp [hecl]
      have heci_s : 0 + eci'.sum = b₁ := by
        dsimp only [eci']; split_ifs with hje
        · clear * - hec_tot hW0z; omega
        · have hne : js.val ≠ u0.val := fun h => hje (Fin.ext h)
          have h1 := hsum_set ec_int u0.val (by clear * - u0 hecl; omega) (b₁ - 1)
          have h2 := hsum_set (ec_int.set u0.val (b₁ - 1)) js.val (by simp [hecl]) 1
          have hget : (ec_int.set u0.val (b₁ - 1))[js.val]'(by simp [hecl]) = 0 := by
            rw [List.getElem_set_ne (Ne.symm hne)]; have := hu0_uniq js hje; clear * - this; omega
          rw [hget] at h2; clear * - h1 h2 hec_tot hec_u0 hW0z hb1; omega
      exact s5_originA1_Dm2_core (d_00 := 0) (d_start := d_start - 1) (eb0 := 1) (ec0 := 0)
        hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
        hb_all hc_all h2_b h2_c js je di' ebi' eci' (by simp [di', hdil]) (by simp [ebi', hebl]) heci_l
        (by dsimp only [di']; clear * - hd_tot hdi_s hds_pos hd00_z; omega)
        (by clear * - hb0_eq hds_pos hd00_z hW0z; omega) (by clear * - hc0_eq hd00_z hW0z; omega)
        (fun i hi => by
          have h := hpt i hi
          constructor
          · by_cases hiu : i = u0.val
            · subst hiu; simp only [di', ebi', List.getElem_set_self]; clear * - h heb_u0 hc1; omega
            · simp only [di', ebi', List.getElem_set_ne (Ne.symm hiu)]; exact h.1
          · by_cases hje : js = u0
            · subst hje
              simp only [eci', ↓reduceIte]
              by_cases hiu : i = js.val
              · subst hiu; simp only [di', List.getElem_set_self, ↓reduceIte] at h ⊢; clear * - h hds_pos; omega
              · simp only [di', List.getElem_set_ne (Ne.symm hiu), hiu, ↓reduceIte] at h ⊢; exact h.2
            · simp only [eci', hje, ↓reduceIte]
              have hne : js.val ≠ u0.val := fun he => hje (Fin.ext he)
              by_cases hiu : i = u0.val
              · subst hiu
                simp only [di', List.getElem_set_self, List.getElem_set_ne hne,
                  show (u0.val = js.val) = False from by simp [Ne.symm hne], ↓reduceIte] at h ⊢
                clear * - h hec_u0 hb1; omega
              · by_cases hijs : i = js.val
                · subst hijs
                  have hjsz : ec_int[js.val]'(hecl.symm ▸ js.isLt) = 0 := by have := hu0_uniq js hje; clear * - this; omega
                  simp only [di', List.getElem_set_ne (Ne.symm hiu), List.getElem_set_self, ↓reduceIte] at h ⊢
                  clear * - h hjsz hds_pos; omega
                · simp only [di', List.getElem_set_ne (Ne.symm hiu), List.getElem_set_ne (Ne.symm hijs),
                    hijs, ↓reduceIte] at h ⊢; exact h.2)
        (by dsimp only [ebi']; clear * - heb_tot hebi_s heb_u0 hW0z hc1; omega) heci_s
        (fun h1 h2 => hjs_ne (by clear * - h1; omega) h2) hsum_f
        (fun u => by
          have h := hcost_leB u
          by_cases hu : u = u0
          · subst hu
            by_cases hje : js = u
            · subst hje; simp only [ebi', eci', ↓reduceIte, List.getElem_set_self]; clear * - h heb_u0 hc1; omega
            · have hne : js.val ≠ u.val := fun he => hje (Fin.ext he)
              simp only [ebi', eci', hje, ↓reduceIte, List.getElem_set_self, List.getElem_set_ne hne]
              clear * - h heb_u0 hec_u0 hb1 hc1; omega
          · have hne : u.val ≠ u0.val := fun he => hu (Fin.ext he)
            by_cases hje : js = u0
            · simp only [ebi', eci', hje, ↓reduceIte, List.getElem_set_ne (Ne.symm hne)]; exact h
            · simp only [ebi', eci', hje, ↓reduceIte]
              by_cases hujs : u = js
              · subst hujs; have hjsz := hu0_uniq u hu
                simp only [List.getElem_set_ne (Ne.symm hne), List.getElem_set_self]
                have hjs_c3 : 3 ≤ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg := by
                  have h := hpt u.val u.isLt; simp only [↓reduceIte] at h; clear * - h hds_pos; omega
                have hc1' := (hcost_add u hjsz (Or.inr hjs_c3)).1; clear * - hc1' hjsz; omega
              · have hne2 : u.val ≠ js.val := fun he => hujs (Fin.ext he)
                simp only [List.getElem_set_ne (Ne.symm hne), List.getElem_set_ne (Ne.symm hne2)]; exact h)
        (Or.inl (by omega)) (Or.inl rfl) hd
    · have hds_z : d_start = 0 := by clear * - hds_pos; omega
      by_cases hde_pos : 0 < d_end
      · let di' := d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
        let eci' := ec_int.set u0.val (b₁ - 1)
        let ebi' := if je = u0 then eb_int else (eb_int.set u0.val (c₁ - 1)).set je.val 1
        have hdi_s := hsum_set d_int u0.val (by clear * - u0 hdil; omega) (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
        have heci_s := hsum_set ec_int u0.val (by clear * - u0 hecl; omega) (b₁ - 1)
        have hebi_l : ebi'.length = M - 1 := by dsimp only [ebi']; split_ifs <;> simp [hebl]
        have hebi_s : 0 + ebi'.sum = c₁ := by
          dsimp only [ebi']; split_ifs with hje
          · clear * - heb_tot hW0z; omega
          · have hne : je.val ≠ u0.val := fun h => hje (Fin.ext h)
            have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) (c₁ - 1)
            have h2 := hsum_set (eb_int.set u0.val (c₁ - 1)) je.val (by simp [hebl]) 1
            have hget : (eb_int.set u0.val (c₁ - 1))[je.val]'(by simp [hebl]) = 0 := by
              rw [List.getElem_set_ne (Ne.symm hne)]; have := hu0_uniq je hje; clear * - this; omega
            rw [hget] at h2; clear * - h1 h2 heb_tot heb_u0 hW0z hc1; omega
        exact s5_originA1_Dm2_core (d_00 := 0) (d_start := 0) (d_end := d_end - 1) (eb0 := 0) (ec0 := 1)
          hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
          hb_all hc_all h2_b h2_c js je di' ebi' eci' (by simp [di', hdil]) hebi_l (by simp [eci', hecl])
          (by dsimp only [di']; clear * - hd_tot hdi_s hde_pos hd00_z hds_z; omega)
          (by clear * - hb0_eq hd00_z hds_z hW0z; omega) (by clear * - hc0_eq hde_pos hd00_z hW0z; omega)
          (fun i hi => by
            have h := hpt i hi
            constructor
            · by_cases hje : je = u0
              · subst hje
                simp only [ebi', ↓reduceIte]
                by_cases hiu : i = je.val
                · subst hiu; simp only [di', List.getElem_set_self, ↓reduceIte] at h ⊢; clear * - h hde_pos; omega
                · simp only [di', List.getElem_set_ne (Ne.symm hiu), hiu, ↓reduceIte] at h ⊢; exact h.1
              · simp only [ebi', hje, ↓reduceIte]
                have hne : je.val ≠ u0.val := fun he => hje (Fin.ext he)
                by_cases hiu : i = u0.val
                · subst hiu
                  simp only [di', List.getElem_set_self, List.getElem_set_ne hne,
                    show (u0.val = je.val) = False from by simp [Ne.symm hne], ↓reduceIte] at h ⊢
                  clear * - h heb_u0 hc1; omega
                · by_cases hije : i = je.val
                  · subst hije
                    have hjez : eb_int[je.val]'(hebl.symm ▸ je.isLt) = 0 := by have := hu0_uniq je hje; clear * - this; omega
                    simp only [di', List.getElem_set_ne (Ne.symm hiu), List.getElem_set_self, ↓reduceIte] at h ⊢
                    clear * - h hjez hde_pos; omega
                  · simp only [di', List.getElem_set_ne (Ne.symm hiu), List.getElem_set_ne (Ne.symm hije),
                      hije, ↓reduceIte] at h ⊢; exact h.1
            · by_cases hiu : i = u0.val
              · subst hiu; simp only [di', eci', List.getElem_set_self, hds_z, ite_self] at h ⊢; clear * - h hec_u0 hb1; omega
              · simp only [di', eci', List.getElem_set_ne (Ne.symm hiu), hds_z, ite_self] at h ⊢; exact h.2)
          hebi_s (by dsimp only [eci']; clear * - hec_tot heci_s hec_u0 hW0z hb1; omega)
          (fun h1 _ => by clear * - h1 hds_z; omega) hsum_f
          (fun u => by
            have h := hcost_leB u
            by_cases hu : u = u0
            · subst hu
              by_cases hje : je = u
              · subst hje; simp only [ebi', eci', ↓reduceIte, List.getElem_set_self]; clear * - h hec_u0 hb1; omega
              · have hne : je.val ≠ u.val := fun he => hje (Fin.ext he)
                simp only [ebi', eci', hje, ↓reduceIte, List.getElem_set_self, List.getElem_set_ne hne]
                clear * - h heb_u0 hec_u0 hb1 hc1; omega
            · have hne : u.val ≠ u0.val := fun he => hu (Fin.ext he)
              by_cases hje : je = u0
              · simp only [ebi', eci', hje, ↓reduceIte, List.getElem_set_ne (Ne.symm hne)]; exact h
              · simp only [ebi', eci', hje, ↓reduceIte]
                by_cases huje : u = je
                · subst huje; have hjez := hu0_uniq u hu
                  simp only [List.getElem_set_ne (Ne.symm hne), List.getElem_set_self]
                  have hje_b3 : 3 ≤ (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg := by
                    have h := hpt u.val u.isLt; simp only [↓reduceIte] at h; clear * - h hde_pos; omega
                  have hc1' := (hcost_add u hjez (Or.inl hje_b3)).1; clear * - hc1' hjez; omega
                · have hne2 : u.val ≠ je.val := fun he => huje (Fin.ext he)
                  simp only [List.getElem_set_ne (Ne.symm hne), List.getElem_set_ne (Ne.symm hne2)]; exact h)
          (Or.inl (by omega)) (Or.inl rfl) hd
      · have hde_z : d_end = 0 := by clear * - hde_pos; omega
        have hb0_3 : (b_cur[0]'(s5_lt0_len hblen hM3)).deg = 3 := by clear * - hb0_eq hd00_z hds_z hW0z; omega
        have hc0_3 : (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3 := by clear * - hc0_eq hd00_z hde_z hW0z; omega
        have hdi_u0_z : d_int[u0.val]'(hdil.symm ▸ u0.isLt) = 0 := by
          have h := hpt u0.val u0.isLt
          rcases hhead_dom with hbd | hcd
          · simp only [hde_z, ite_self] at h
            have hle := hbd _ (List.getElem_mem (l := b_cur) (n := u0.val + 1) (by clear * - u0 hblen; omega))
            clear * - h hle hb0_3 heb_u0 hc1; omega
          · simp only [hds_z, ite_self] at h
            have hle := hcd _ (List.getElem_mem (l := c_in) (n := u0.val + 1) (by clear * - u0 hclen; omega))
            clear * - h hle hc0_3 hec_u0 hb1; omega
        by_cases hv_z : ∃ v : Fin (M - 1), v ≠ u0 ∧ d_int[v.val]'(hdil.symm ▸ v.isLt) = 0
        · rcases hv_z with ⟨v, hv_ne, hv_di0⟩
          have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
          let b_sw := b_cur.swap (u0.val + 1) (v.val + 1)
          have hbsw_len : b_sw.length = M := by simp [b_sw, hblen]
          have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) :=
            Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
          have hbsw_0 : b_sw[0]'(s5_lt0_len hbsw_len hM3) = b_cur[0]'(s5_lt0_len hblen hM3) :=
            List.getElem_swap_of_ne (by omega) (by omega) _
          have hbsw_u0 : b_sw[u0.val + 1]'(s5_lt_succ_len hbsw_len u0.isLt) = b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt) := by rw [List.getElem_swap_left]; rw [dif_pos (by omega)]
          have hbsw_v : b_sw[v.val + 1]'(s5_lt_succ_len hbsw_len v.isLt) = b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt) := by rw [List.getElem_swap_right]; rw [dif_pos (by omega)]
          have hbsw_o : ∀ i (hi : i < M), i ≠ u0.val + 1 → i ≠ v.val + 1 →
              b_sw[i]'(by clear * - hi hbsw_len; omega) = b_cur[i]'(by clear * - hi hblen; omega) := fun i hi h1 h2 =>
            List.getElem_swap_of_ne h1 h2 _
          let ebi' := (eb_int.set u0.val 0).set v.val c₁
          have hebi'_l : ebi'.length = M - 1 := by simp [ebi', hebl]
          have hebi'_s : 0 + ebi'.sum = c₁ := by
            have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) 0
            have h2 := hsum_set (eb_int.set u0.val 0) v.val (by simp [hebl]) c₁
            have hget : (eb_int.set u0.val 0)[v.val]'(by simp [hebl]) = 0 := by
              rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
            rw [hget] at h2; dsimp only [ebi']; clear * - h1 h2 heb_tot heb_u0 hW0z; omega
          have hbv2 : (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).deg = 2 := by
            have h := hpt v.val v.isLt; simp only [hde_z, ite_self] at h; have hz := hu0_uniq v hv_ne; clear * - h hz hv_di0; omega
          have hcv2 : (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg = 2 := by
            have h := hpt v.val v.isLt; simp only [hds_z, ite_self] at h; have hz := hu0_uniq v hv_ne; clear * - h hz hv_di0; omega
          have hbu0_deg : (b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt)).deg = 2 + c₁ := by
            have h := hpt u0.val u0.isLt; simp only [hde_z, ite_self] at h; clear * - h hdi_u0_z heb_u0; omega
          have hcu0_deg : (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).deg = 2 + b₁ := by
            have h := hpt u0.val u0.isLt; simp only [hds_z, ite_self] at h; clear * - h hdi_u0_z hec_u0; omega
          have hb_le3 : ∀ w : Fin (M - 1), w ≠ u0 → (b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).deg ≤ 3 := fun w hw => by
            have h := hpt w.val w.isLt; simp only [hds_z, hde_z, ite_self] at h; have hz := hu0_uniq w hw
            rcases hhead_dom with hbd | hcd
            · have hle := hbd _ (List.getElem_mem (n := w.val + 1) (by clear * - w hblen; omega)); clear * - h hle hz hb0_3; omega
            · have hle := hcd _ (List.getElem_mem (n := w.val + 1) (by clear * - w hclen; omega)); clear * - h hle hz hc0_3; omega
          have hc_le3 : ∀ w : Fin (M - 1), w ≠ u0 → (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).deg ≤ 3 := fun w hw => by
            have h := hpt w.val w.isLt; simp only [hds_z, hde_z, ite_self] at h; have hz := hu0_uniq w hw
            rcases hhead_dom with hbd | hcd
            · have hle := hbd _ (List.getElem_mem (n := w.val + 1) (by clear * - w hblen; omega)); clear * - h hle hz hb0_3; omega
            · have hle := hcd _ (List.getElem_mem (n := w.val + 1) (by clear * - w hclen; omega)); clear * - h hle hz hc0_3; omega
          have hms_df : s5ItemsDF b_sw = s5ItemsDF b_cur := by
            simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbsw_ms
          have hms_ds : s5ItemsDS b_sw = s5ItemsDS b_cur := by
            simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbsw_ms
          have hms_wm : s5ItemsWMs b_sw = s5ItemsWMs b_cur := by
            simpa [s5ItemsWMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbsw_ms
          have hms_be : s5ItemsBExt b_sw = s5ItemsBExt b_cur := by
            simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbsw_ms
          have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt b_cur := by
            simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbsw_ms
          rw [← hbsw_ms]
          exact s5_originA1_Dm2_core (eb0 := 0) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_sw c_in hbsw_len hclen
            (fun it hit => hb_all it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) hc_all
            (fun it hit => h2_b it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) h2_c
            js je d_int ebi' ec_int hdil hebi'_l hecl hd_tot (by rw [hbsw_0]; clear * - hb0_eq hW0z; omega) hc0_eq
            (fun i hi => by
              have h := hpt i hi; refine ⟨?_, h.2⟩
              by_cases hiu : i = u0.val
              · subst hiu; rw [hbsw_u0]
                simp only [ebi', List.getElem_set_ne hne_val, List.getElem_set_self, hde_z, ite_self]
                clear * - hdi_u0_z hbv2; omega
              · by_cases hiv : i = v.val
                · subst hiv; rw [hbsw_v]; simp only [ebi', List.getElem_set_self, hde_z, ite_self]
                  have hu := hpt u0.val u0.isLt; simp only [hde_z, ite_self] at hu; clear * - hu hdi_u0_z hv_di0 heb_u0; omega
                · rw [hbsw_o (i + 1) (by clear * - hi; omega) (by clear * - hiu; omega) (by clear * - hiv; omega)]
                  simp only [ebi', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]; exact h.1)
            hebi'_s hec_tot hjs_ne (by rw [hms_df]; exact hsum_f)
            (fun u => by
              by_cases hu : u = u0
              · subst u; rw [hbsw_u0]; simp only [ebi', List.getElem_set_ne hne_val, List.getElem_set_self]
                have hsw := hswap_c_ok u0 v hv_ne hb0_3 hc0_3 hbv2 hcv2 hcu0_deg hc_le3
                clear * - hsw hec_u0; omega
              · by_cases hv' : u = v
                · subst u; rw [hbsw_v]; simp only [ebi', List.getElem_set_self]
                  have hcvz := hu0_uniq v hv_ne
                  have hsw := hswap_b_ok u0 v hv_ne hb0_3 hc0_3 hbv2 hcv2 hbu0_deg hb_le3
                  clear * - hsw hcvz; omega
                · have hne1 : u.val ≠ u0.val := fun he => hu (Fin.ext he)
                  have hne2 : u.val ≠ v.val := fun he => hv' (Fin.ext he)
                  rw [hbsw_o (u.val + 1) (by clear * - u; omega) (by clear * - hne1; omega) (by clear * - hne2; omega)]
                  simp only [ebi', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
                  exact hcost_leB u)
            (Or.inr ⟨u0, v, hv_ne.symm, by clear * - hec_u0 hb1; omega,
              by simp only [ebi', List.getElem_set_self]; clear * - hc1; omega⟩)
            (Or.inl hd00_z) (by rw [hms_ds]; exact hd)
        · push Not at hv_z
          by_cases hE3 : 3 ≤ b₁ + c₁
          · let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
            have hv_ne : v ≠ u0 := by
              intro h; have := congrArg Fin.val h; dsimp only [v] at this; split_ifs at this <;> simp at this <;> omega
            have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
            have hv_pos : 0 < d_int[v.val]'(hdil.symm ▸ v.isLt) := Nat.pos_of_ne_zero (hv_z v hv_ne)
            let di' := (d_int.set u0.val 1).set v.val (d_int[v.val]'(hdil.symm ▸ v.isLt) - 1)
            let ebi' := (eb_int.set u0.val (c₁ - 1)).set v.val 1
            let eci' := (ec_int.set u0.val (b₁ - 1)).set v.val 1
            have hdi'_s : di'.sum = d_int.sum := by
              have h1 := hsum_set d_int u0.val (by clear * - u0 hdil; omega) 1
              have h2 := hsum_set (d_int.set u0.val 1) v.val (by simp [hdil]) (d_int[v.val]'(hdil.symm ▸ v.isLt) - 1)
              have hget : (d_int.set u0.val 1)[v.val]'(by simp [hdil]) = d_int[v.val]'(hdil.symm ▸ v.isLt) :=
                List.getElem_set_ne (Ne.symm hne_val) _
              rw [hget] at h2; dsimp only [di']; clear * - h1 h2 hdi_u0_z hv_pos; omega
            have hebi'_s : eb0 + ebi'.sum = c₁ := by
              have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) (c₁ - 1)
              have h2 := hsum_set (eb_int.set u0.val (c₁ - 1)) v.val (by simp [hebl]) 1
              have hget : (eb_int.set u0.val (c₁ - 1))[v.val]'(by simp [hebl]) = 0 := by
                rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
              rw [hget] at h2; dsimp only [ebi']; clear * - h1 h2 heb_tot heb_u0 hc1; omega
            have heci'_s : ec0 + eci'.sum = b₁ := by
              have h1 := hsum_set ec_int u0.val (by clear * - u0 hecl; omega) (b₁ - 1)
              have h2 := hsum_set (ec_int.set u0.val (b₁ - 1)) v.val (by simp [hecl]) 1
              have hget : (ec_int.set u0.val (b₁ - 1))[v.val]'(by simp [hecl]) = 0 := by
                rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
              rw [hget] at h2; dsimp only [eci']; clear * - h1 h2 hec_tot hec_u0 hb1; omega
            exact s5_originA1_Dm2_core hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
              hb_all hc_all h2_b h2_c js je di' ebi' eci' (by simp [di', hdil]) (by simp [ebi', hebl]) (by simp [eci', hecl])
              (by clear * - hd_tot hdi'_s; omega) hb0_eq hc0_eq
              (fun i hi => by
                have h := hpt i hi
                by_cases hiu : i = u0.val
                · subst hiu
                  simp only [di', ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
                  clear * - h hdi_u0_z heb_u0 hec_u0 hb1 hc1; omega
                · by_cases hiv : i = v.val
                  · subst hiv; have hvz := hu0_uniq v hv_ne
                    simp only [di', ebi', eci', List.getElem_set_self]
                    clear * - h hvz hv_pos; omega
                  · simp only [di', ebi', eci', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]
                    exact h)
              hebi'_s heci'_s hjs_ne hsum_f
              (fun u => by
                by_cases hu : u = u0
                · subst hu; simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
                  have h := hcost_leB u; clear * - h heb_u0 hec_u0 hb1 hc1; omega
                · by_cases hv' : u = v
                  · subst hv'; simp only [ebi', eci', List.getElem_set_self]
                    have hv_b3 : 3 ≤ (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).deg := by
                      have h := hpt v.val v.isLt; clear * - h hv_pos; omega
                    have h3 := (hcost_add v (hu0_uniq v hv_ne) (Or.inl hv_b3)).2 hE3; clear * - h3; omega
                  · have hne1 : u.val ≠ u0.val := fun he => hu (Fin.ext he)
                    have hne2 : u.val ≠ v.val := fun he => hv' (Fin.ext he)
                    simp only [ebi', eci', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
                    exact hcost_leB u)
              (Or.inr ⟨u0, v, hv_ne.symm,
                by simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]; clear * - hE3 hb1 hc1; omega,
                by simp only [ebi', eci', List.getElem_set_self]; clear * - ; omega⟩)
              (Or.inl hd00_z) hd
          · exfalso
            have hb1_1 : b₁ = 1 := by clear * - hb1 hc1 hE3; omega
            have hc1_1 : c₁ = 1 := by clear * - hb1 hc1 hE3; omega
            have hdi_all : ∀ v : Fin (M - 1), v ≠ u0 → d_int[v.val]'(hdil.symm ▸ v.isLt) = 1 := fun v hv => by
              have hge1 : 1 ≤ d_int[v.val]'(hdil.symm ▸ v.isLt) := Nat.pos_of_ne_zero (hv_z v hv)
              have h := hpt v.val v.isLt; have hz := hu0_uniq v hv
              rcases hhead_dom with hbd | hcd
              · have hle := hbd _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega)); clear * - hge1 h hz hle hb0_3 hde_z; omega
              · have hle := hcd _ (List.getElem_mem (n := v.val + 1) (by clear * - v hclen; omega)); clear * - hge1 h hz hle hc0_3 hds_z; omega
            exact hna3 ⟨fun it hit => by
              rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
              cases i with | zero => exact hb0_3 | succ j =>
                have hj := hpt j (by clear * - hi hblen; omega)
                simp only [hde_z, ite_self] at hj
                by_cases hju : j = u0.val
                · subst hju; clear * - hj hdi_u0_z heb_u0 hc1_1; omega
                · have h1 := hdi_all ⟨j, by clear * - hi hblen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  have hz := hu0_uniq ⟨j, by clear * - hi hblen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  dsimp only at h1 hz; clear * - hj h1 hz; omega,
              fun it hit => by
              rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
              cases i with | zero => exact hc0_3 | succ j =>
                have hj := hpt j (by clear * - hi hclen; omega)
                simp only [hds_z, ite_self] at hj
                by_cases hju : j = u0.val
                · subst hju; clear * - hj hdi_u0_z hec_u0 hb1_1; omega
                · have h1 := hdi_all ⟨j, by clear * - hi hclen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  have hz := hu0_uniq ⟨j, by clear * - hi hclen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  dsimp only at h1 hz; clear * - hj h1 hz; omega,
              by
                have hdis : d_int.sum = M - 2 := by
                  have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil.symm ▸ k.isLt)) := by
                    apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
                  have hsum_of : d_int.sum = (List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil.symm ▸ k.isLt))).sum :=
                    congrArg List.sum hof
                  rw [hsum_of, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0), hdi_u0_z, zero_add]
                  have heq : ∑ k ∈ Finset.univ.erase u0, d_int[k.val]'(hdil.symm ▸ k.isLt) =
                      ∑ _ ∈ Finset.univ.erase u0, 1 := Finset.sum_congr rfl (fun k hk => hdi_all k (Finset.ne_of_mem_erase hk))
                  rw [heq]; simp; clear * - hM3; omega
                clear * - hd_tot hd00_z hds_z hde_z hdis; omega, hb1_1, hc1_1⟩


private lemma s5_F3A_dm2_from_alloc_sym {d M p q t sr b₁ c₁ d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (h2_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ c_in, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hhead_dom : (∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg) ∨
      (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg))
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
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_u1z : ∀ v : Fin (M - 1),
      (3 ≤ (b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).deg ∨
        3 ≤ (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).deg ∨
        (0 < d_00 ∧ 4 ≤ M ∧
          (((b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).ops ++ (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length = 0)) →
      2 * ((b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).dF) ≤
        s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁))
    (hcost_add : eb0 + ec0 = 0 →
      (∃ u0 : Fin (M - 1), ∀ v : Fin (M - 1), v ≠ u0 → eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0) →
      ∀ v : Fin (M - 1), eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 →
      (3 ≤ (b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).deg ∨
        3 ≤ (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).deg) →
      2 + ((b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).dF) ≤ (t - M) + q - 1))
    (hswap_b_ok : ∀ (u0 v : Fin (M - 1)), v ≠ u0 →
      (b_cur[0]'(s5_lt0 hblen hM3)).deg = 3 →
      (c_in[0]'(s5_lt0 hclen hM3)).deg = 3 →
      (b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).deg = 2 →
      (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).deg = 2 →
      (b_cur[u0.val + 1]'(s5_succ_lt hblen u0.isLt)).deg = 2 + c₁ →
      (∀ w : Fin (M - 1), w ≠ u0 → (b_cur[w.val + 1]'(s5_succ_lt hblen w.isLt)).deg ≤ 3) →
      1 + ((b_cur[u0.val + 1]'(s5_succ_lt hblen u0.isLt)).dF +
        (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).dF) + c₁ ≤ (t - M) + q - 1)
    (hswap_c_ok : ∀ (u0 v : Fin (M - 1)), v ≠ u0 →
      (b_cur[0]'(s5_lt0 hblen hM3)).deg = 3 →
      (c_in[0]'(s5_lt0 hclen hM3)).deg = 3 →
      (b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).deg = 2 →
      (c_in[v.val + 1]'(s5_succ_lt hclen v.isLt)).deg = 2 →
      (c_in[u0.val + 1]'(s5_succ_lt hclen u0.isLt)).deg = 2 + b₁ →
      (∀ w : Fin (M - 1), w ≠ u0 → (c_in[w.val + 1]'(s5_succ_lt hclen w.isLt)).deg ≤ 3) →
      1 + ((b_cur[v.val + 1]'(s5_succ_lt hblen v.isLt)).dF +
        (c_in[u0.val + 1]'(s5_succ_lt hclen u0.isLt)).dF) + b₁ ≤ (t - M) + q - 1)
    (hd00_W0 : d_00 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0)
    (hna3 : ¬ ((∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hd00_ok : d_00 = 0 ∨ M = 3 ∨
      (∀ u : Fin (M - 1), (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) +
        (((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length = 0 →
        2 * ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) ≤ s5ItemsDF b_cur + s5ItemsDF c_in + (b₁ + c₁)) ∧
      ((1 ≤ (eb0 + ec0) + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length) ∨
        ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
            (((b_cur[u1.val + 1]'(s5_lt_succ_len hblen u1.isLt)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∧
          1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
            (((b_cur[u2.val + 1]'(s5_lt_succ_len hblen u2.isLt)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∧
          ∀ v : Fin (M - 1), v ≠ u1 → v ≠ u2 →
            1 + ((b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF + (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF) +
              (eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt)) ≤
              (t - M) + ((b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF) + (eb0 + ec0) + 1) := by
    by_cases h0 : d_00 = 0
    · exact Or.inl h0
    by_cases h3 : M = 3
    · exact Or.inr (Or.inl h3)
    have hW0p : 1 ≤ eb0 + ec0 := by rcases hd00_W0 with h | h | h; exact (h0 h).elim; exact (h3 h).elim; exact h
    exact Or.inr (Or.inr ⟨fun u hu_z => h2D_u1z u (Or.inr (Or.inr ⟨by clear * - h0; omega, by clear * - hM3 h3; omega, by clear * - hu_z; omega⟩)),
      Or.inl (by clear * - hW0p; omega)⟩)
  by_cases hsep : 1 ≤ (eb0 + ec0) + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∨
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
          (((b_cur[u1.val + 1]'(s5_lt_succ_len hblen u1.isLt)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∧
        1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
          (((b_cur[u2.val + 1]'(s5_lt_succ_len hblen u2.isLt)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  · exact s5_originA1_Dm2_core hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
      hb_all hc_all h2_b h2_c js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq hpt
      heb_tot hec_tot hjs_ne hsum_f hcost_leB hsep hd00_ok hd
  · push Not at hsep
    have hW0z : eb0 + ec0 = 0 := by clear * - hsep; omega
    have hex_u0 : ∃ u0 : Fin (M - 1), 1 ≤ eb_int[u0.val]'(hebl.symm ▸ u0.isLt) + ec_int[u0.val]'(hecl.symm ▸ u0.isLt) := by
      by_contra hall0; push Not at hall0
      have hz : eb_int.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have := hall0 ⟨i, by clear * - hi hebl; omega⟩; dsimp only at this; clear * - this; omega)
      clear * - hz heb_tot hW0z hc1; omega
    rcases hex_u0 with ⟨u0, hu0_pos⟩
    have hu0_uniq : ∀ v : Fin (M - 1), v ≠ u0 → eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 := fun v hv => by
      have := hsep.2 u0 v hv.symm (by clear * - hu0_pos; omega); clear * - this; omega
    exact s5_F3A_dm2_W0z_sym hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_cur c_in hblen hclen
      hb_all hc_all h2_b h2_c hhead_dom js je d_int eb_int ec_int hdil hebl hecl hd_tot hb0_eq hc0_eq
      hpt heb_tot hec_tot hjs_ne hsum_f hW0z ⟨u0, hu0_uniq⟩ hcost_leB h2D_u1z
      (hcost_add hW0z ⟨u0, hu0_uniq⟩) hswap_b_ok hswap_c_ok hna3 hd


private lemma s5_F3A_dm2_deg2_both_swap_b4 {d M p q t sr b₁ c₁ d00 ds de eb0 ec0 : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg)
    (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hdt : d00 + ds + de + di.sum = sr)
    (hb0e : 3 + d00 + ds + eb0 = (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg)
    (hc0e : 3 + d00 + de + ec0 = (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) =
        (bf[i + 1]'(s5_succ_lt hbfl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) =
        (cf[i + 1]'(s5_succ_lt hcfl hi)).deg)
    (hebt : eb0 + ebi.sum = c₁) (hect : ec0 + eci.sum = b₁)
    (hdom_d00 : 0 < d00 → ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hd00_pos : 0 < d00) (u : Fin (M - 1))
    (hbu2 : (bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).deg = 2)
    (hcu2 : (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).deg = 2)
    (hsum_bc : b₁ + c₁ ≤ 3) (hW0_pos : 1 ≤ eb0 + ec0)
    (hcost_oth : ∀ w : Fin (M - 1), w ≠ u →
      1 + ((bf[w.val + 1]'(s5_succ_lt hbfl w.isLt)).dF + (cf[w.val + 1]'(s5_succ_lt hcfl w.isLt)).dF) + (b₁ + c₁) ≤ (t - M) + q - 1 ∧
      1 + ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[w.val + 1]'(s5_succ_lt hcfl w.isLt)).dF) + b₁ ≤ (t - M) + q - 1 ∧
      1 + ((bf[w.val + 1]'(s5_succ_lt hbfl w.isLt)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) + c₁ ≤ (t - M) + q - 1)
    (hoth3 : ∀ v : Fin (M - 1), v ≠ u →
      3 ≤ (bf[v.val + 1]'(s5_succ_lt hbfl v.isLt)).deg ∧ 3 ≤ (cf[v.val + 1]'(s5_succ_lt hcfl v.isLt)).deg)
    (hb4 : (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ 4)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hM3 : 3 ≤ M := by clear * - hM4; omega
  have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
      (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
    intro L; induction L with | nil => intro _ h; simp at h | cons a r ih =>
      intro idx hidx val; cases idx with | zero => simp; omega | succ k =>
        have h := ih k (by simp at hidx; clear * - hidx; omega) val
        simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
  have hptu := hpt u.val u.isLt
  have hdi_u0 : di[u.val]'(hdil.symm ▸ u.isLt) = 0 := by clear * - hptu hbu2; omega
  have heb_u0 : ebi[u.val]'(hebl.symm ▸ u.isLt) = 0 := by clear * - hptu hbu2; omega
  have hec_u0 : eci[u.val]'(hecl.symm ▸ u.isLt) = 0 := by clear * - hptu hcu2; omega
  have hd00_1 : d00 = 1 := by clear * - hd00_pos hb0e hb4; omega
  have hds_0 : ds = 0 := by clear * - hd00_pos hb0e hb4; omega
  have heb0_0 : eb0 = 0 := by clear * - hd00_pos hb0e hb4; omega
  have hb0_4 : (bf[0]'(s5_lt0_len4 hbfl hM4)).deg = 4 := by clear * - hd00_pos hb0e hb4; omega
  have hec0_pos : 1 ≤ ec0 := by clear * - hW0_pos heb0_0; omega
  have hex_we : ∃ w_e : Fin (M - 1), 1 ≤ ebi[w_e.val]'(hebl.symm ▸ w_e.isLt) := by
    by_contra hall0; push Not at hall0
    have hz : ebi.sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      have := hall0 ⟨i, by clear * - hi hebl; omega⟩; dsimp only at this; clear * - this; omega)
    clear * - hz hebt heb0_0 hc1; omega
  rcases hex_we with ⟨w_e, hwe_1⟩
  have hwe_ne_u : w_e ≠ u := fun h => by subst h; clear * - hwe_1 heb_u0; omega
  have hebi_le1 : ∀ k : Fin (M - 1), ebi[k.val]'(hebl.symm ▸ k.isLt) ≤ 1 := fun k => by
    by_cases hc1_2 : c₁ = 2
    · have hb1_1 : b₁ = 1 := by clear * - hc1_2 hsum_bc hb1; omega
      have hec0_1 : ec0 = 1 := by clear * - hec0_pos hect hb1_1; omega
      have hd := hdom_d00 hd00_pos k.val k.isLt; clear * - hd heb0_0 hec0_1; omega
    · have hle := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := k.val) (by clear * - k hebl; omega))
      clear * - hle hebt hc1 hc1_2 hsum_bc hb1; omega
  have hclose_c_swap : ∀ (v : Fin (M - 1)) (hvu : v ≠ u) (de' ec0' : ℕ) (eci' : List ℕ)
      (hecl' : eci'.length = M - 1), ec0' + eci'.sum = b₁ →
      1 + de' = 1 + de + di[v.val]'(hdil.symm ▸ v.isLt) →
      3 + de' + ec0' = (cf[0]'(s5_lt0_len4 hcfl hM4)).deg →
      (∀ i (hi : i < M - 1), i ≠ u.val → i ≠ v.val →
        (if i = je.val then de else 0) = 0 ∧ eci'[i]'(hecl'.symm ▸ hi) = eci[i]'(hecl.symm ▸ hi)) →
      2 + 1 + eci'[u.val]'(hecl'.symm ▸ u.isLt) = (cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).deg →
      2 + de' + ebi[v.val]'(hebl.symm ▸ v.isLt) = (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).deg →
      eci'[v.val]'(hecl'.symm ▸ v.isLt) = 0 →
      (1 ≤ ec0' ∨ 1 ≤ eci'[u.val]'(hecl'.symm ▸ u.isLt)) →
      S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
    intro v hvu de' ec0' eci' hecl' hect' hsum_d hc0' hoth_e hcu' hbv' hecv' hsep_c
    have hne_val : v.val ≠ u.val := fun h => hvu (Fin.ext h)
    let c_sw := cf.swap (u.val + 1) (v.val + 1)
    have hcsw_l : c_sw.length = M := by simp [c_sw, hcfl]
    have hcsw_ms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item) := Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
    have hcsw_0 : c_sw[0]'(by clear * - hM4 hcsw_l; omega) = cf[0]'(s5_lt0_len4 hcfl hM4) :=
      List.getElem_swap_of_ne (by omega) (by omega) _
    have hcsw_u : c_sw[u.val + 1]'(by clear * - u hcsw_l; omega) = cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt) := by rw [List.getElem_swap_left]; rw [dif_pos (by omega)]
    have hcsw_v : c_sw[v.val + 1]'(by clear * - v hcsw_l; omega) = cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt) := by rw [List.getElem_swap_right]; rw [dif_pos (by omega)]
    have hcsw_o : ∀ i (hi : i < M), i ≠ u.val + 1 → i ≠ v.val + 1 →
        c_sw[i]'(by clear * - hi hcsw_l; omega) = cf[i]'(by clear * - hi hcfl; omega) := fun i hi h1 h2 =>
      List.getElem_swap_of_ne h1 h2 _
    let di' := di.set v.val 0
    have hdi'_s : di'.sum + di[v.val]'(hdil.symm ▸ v.isLt) = di.sum + 0 :=
      hsum_set di v.val (by clear * - v hdil; omega) 0
    have hms_df : s5ItemsDF c_sw = s5ItemsDF cf := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcsw_ms
    have hms_ds : s5ItemsDS c_sw = s5ItemsDS cf := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcsw_ms
    have hms_cm : s5ItemsCMs c_sw = s5ItemsCMs cf := by simpa [s5ItemsCMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbc)) hcsw_ms
    have hms_be : s5ItemsBExt c_sw = s5ItemsBExt cf := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcsw_ms
    have hms_ce : s5ItemsCExt c_sw = s5ItemsCExt cf := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcsw_ms
    rw [← hcsw_ms]
    exact s5_originA1_Dm2_core (d_00 := 0) (d_start := 1) (d_end := de') (eb0 := 0) (ec0 := ec0')
      hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 bf c_sw hbfl hcsw_l
      hbf_all (fun it hit => hcf_all it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit)))
      h2_b (fun it hit => h2_c it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit)))
      u v di' ebi eci' (by simp [di', hdil]) hebl hecl'
      (by clear * - hdt hd00_1 hds_0 hdi'_s hsum_d; omega)
      (by clear * - hb0_4; omega) (by rw [hcsw_0]; clear * - hc0'; omega)
      (fun i hi => by
        by_cases hiu : i = u.val
        · subst hiu; rw [hcsw_u]
          simp only [di', List.getElem_set_ne hne_val, hdi_u0, heb_u0, show (u.val = v.val) = False from by simp [Ne.symm hne_val], ↓reduceIte]
          exact ⟨by clear * - hbu2; omega, by clear * - hcu'; omega⟩
        · by_cases hiv : i = v.val
          · subst hiv; rw [hcsw_v]
            simp only [di', List.getElem_set_self, show (v.val = u.val) = False from by simp [hne_val], ↓reduceIte]
            exact ⟨by clear * - hbv'; omega, by clear * - hecv' hcu2; omega⟩
          · rw [hcsw_o (i + 1) (by clear * - hi; omega) (by clear * - hiu; omega) (by clear * - hiv; omega)]
            have h := hpt i hi; have ho := hoth_e i hi hiu hiv
            simp only [di', List.getElem_set_ne (Ne.symm hiv), hiu, hiv, ↓reduceIte]
            simp only [hds_0, ite_self, ho.1] at h
            exact ⟨by clear * - h; omega, by rw [ho.2]; clear * - h; omega⟩)
      (by clear * - hebt heb0_0; omega) hect' (fun _ _ => hvu.symm) (by rw [hms_df]; exact hsum_f)
      (fun w => by
        by_cases hwu : w = u
        · subst w; rw [hcsw_u]; have hc := (hcost_oth v hvu).2.1
          have hle := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega))
          clear * - hc heb_u0 hle hect'; omega
        · by_cases hwv : w = v
          · subst w; rw [hcsw_v]; have hc := (hcost_oth v hvu).2.2
            have hle := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := v.val) (by clear * - v hebl; omega))
            clear * - hc hecv' hle hebt; omega
          · rw [hcsw_o (w.val + 1) (by clear * - w; omega) (fun h => hwu (Fin.ext (by clear * - h; omega))) (fun h => hwv (Fin.ext (by clear * - h; omega)))]
            have hc := (hcost_oth w hwu).1
            have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := w.val) (by clear * - w hebl; omega))
            have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := w.val) (by clear * - w hecl'; omega))
            clear * - hc h1 h2 hebt hect'; omega)
      (by rcases hsep_c with h1 | h2
          · exact Or.inl (by clear * - h1; omega)
          · exact Or.inr ⟨w_e, u, hwe_ne_u, by clear * - hwe_1; omega, by clear * - h2; omega⟩)
      (Or.inl rfl) (by rw [hms_ds]; exact hd)
  by_cases hde : 0 < de
  · have hje_ne_u : je ≠ u := fun h => by subst h; simp only [↓reduceIte] at hptu; clear * - hptu hbu2 hde; omega
    have hptje := hpt je.val je.isLt; simp only [↓reduceIte, hds_0, ite_self] at hptje
    have hje_c3 := (hoth3 je hje_ne_u).2
    have hje_ble := hb_dom _ (List.getElem_mem (n := je.val + 1) (by clear * - je hbfl; omega))
    by_cases hje_ec0 : eci[je.val]'(hecl.symm ▸ je.isLt) = 0
    · have hde_1 : de = 1 := by clear * - hptje hje_c3 hje_ble hb0_4 hje_ec0 hde; omega
      have hdi_je1 : di[je.val]'(hdil.symm ▸ je.isLt) = 1 := by clear * - hptje hje_c3 hje_ble hb0_4 hje_ec0 hde; omega
      have heb_je0 : ebi[je.val]'(hebl.symm ▸ je.isLt) = 0 := by clear * - hptje hje_c3 hje_ble hb0_4 hje_ec0 hde; omega
      exact hclose_c_swap je hje_ne_u 2 ec0 eci hecl hect
        (by clear * - hde_1 hdi_je1; omega) (by clear * - hc0e hd00_1 hde_1; omega)
        (fun i hi _ hiv => ⟨by rw [if_neg hiv], rfl⟩)
        (by clear * - hptje hdi_je1 hje_ec0 hec_u0; omega)
        (by clear * - hptje hdi_je1 hde_1 heb_je0; omega) hje_ec0 (Or.inl hec0_pos)
    · have hje_ec_le := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := je.val) (by clear * - je hecl; omega))
      have hje_ec1 : eci[je.val]'(hecl.symm ▸ je.isLt) = 1 := by clear * - hje_ec0 hje_ec_le hect hec0_pos hsum_bc hc1; omega
      have hec0_1 : ec0 = 1 := by clear * - hje_ec1 hje_ec_le hect hec0_pos hsum_bc hc1; omega
      have hje_eb0 : ebi[je.val]'(hebl.symm ▸ je.isLt) = 0 := by
        have hd := hdom_d00 hd00_pos je.val je.isLt; clear * - hd hje_ec1 heb0_0 hec0_1; omega
      have hdi_rng : di[je.val]'(hdil.symm ▸ je.isLt) = 0 ∨ di[je.val]'(hdil.symm ▸ je.isLt) = 1 := by
        clear * - hptje hje_ble hb0_4 hde hje_eb0; omega
      rcases hdi_rng with hdi0 | hdi1
      · let eci' := eci.set je.val 0
        have heci'_l : eci'.length = M - 1 := by simp only [eci', List.length_set, hecl]
        have heci'_s : eci'.sum + eci[je.val]'(hecl.symm ▸ je.isLt) = eci.sum + 0 :=
          hsum_set eci je.val (by clear * - je hecl; omega) 0
        exact hclose_c_swap je hje_ne_u de 2 eci' heci'_l
          (by clear * - heci'_s hect hec0_1 hje_ec1; omega)
          (by clear * - hdi0; omega) (by clear * - hc0e hd00_1 hec0_1; omega)
          (fun i hi _ hiv => ⟨by rw [if_neg hiv], by simp only [eci', List.getElem_set_ne (Ne.symm hiv)]⟩)
          (by simp only [eci', List.getElem_set_ne (fun h => hje_ne_u (Fin.ext h))]; clear * - hptje hdi0 hje_ec1 hec_u0; omega)
          (by clear * - hptje hdi0 hje_eb0; omega)
          (by simp only [eci', List.getElem_set_self]) (Or.inl (by omega))
      · have hde_1 : de = 1 := by clear * - hptje hje_ble hb0_4 hde hdi1 hje_eb0; omega
        let eci1 := eci.set je.val 0
        have heci1_l : eci1.length = M - 1 := by simp only [eci1, List.length_set, hecl]
        have heci1_s : eci1.sum + eci[je.val]'(hecl.symm ▸ je.isLt) = eci.sum + 0 :=
          hsum_set eci je.val (by clear * - je hecl; omega) 0
        let eci' := eci1.set u.val 1
        have heci'_l : eci'.length = M - 1 := by simp only [eci', List.length_set, heci1_l]
        have heci'_s : eci'.sum + eci1[u.val]'(heci1_l.symm ▸ u.isLt) = eci1.sum + 1 :=
          hsum_set eci1 u.val (heci1_l.symm ▸ u.isLt) 1
        have heci1_u : eci1[u.val]'(heci1_l.symm ▸ u.isLt) = 0 := by
          simp only [eci1, List.getElem_set_ne (fun h => hje_ne_u (Fin.ext h))]; exact hec_u0
        exact hclose_c_swap je hje_ne_u 2 1 eci' heci'_l
          (by clear * - heci'_s heci1_s heci1_u hect hec0_1 hje_ec1; omega)
          (by clear * - hde_1 hdi1; omega) (by clear * - hc0e hd00_1 hde_1 hec0_1; omega)
          (fun i hi hiu hiv => ⟨by rw [if_neg hiv], by simp only [eci', eci1, List.getElem_set_ne (Ne.symm hiu), List.getElem_set_ne (Ne.symm hiv)]⟩)
          (by simp only [eci', List.getElem_set_self]; clear * - hptje hdi1 hje_ec1; omega)
          (by clear * - hptje hdi1 hde_1 hje_eb0; omega)
          (by simp only [eci', eci1, List.getElem_set_ne (fun h => hje_ne_u (Fin.ext h.symm)), List.getElem_set_self]) (Or.inl le_rfl)
  · have hde_0 : de = 0 := by clear * - hde; omega
    by_cases heci_ex : ∃ z_e : Fin (M - 1), 1 ≤ eci[z_e.val]'(hecl.symm ▸ z_e.isLt)
    · rcases heci_ex with ⟨z_e, hze_pos⟩
      have hze_ne_u : z_e ≠ u := fun h => by subst h; clear * - hze_pos hec_u0; omega
      have hze_le := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := z_e.val) (by clear * - z_e hecl; omega))
      have hze_ec1 : eci[z_e.val]'(hecl.symm ▸ z_e.isLt) = 1 := by clear * - hze_pos hze_le hect hec0_pos hsum_bc hc1; omega
      have hec0_1 : ec0 = 1 := by clear * - hze_ec1 hze_le hect hec0_pos hsum_bc hc1; omega
      have hze_eb0 : ebi[z_e.val]'(hebl.symm ▸ z_e.isLt) = 0 := by
        have hd := hdom_d00 hd00_pos z_e.val z_e.isLt; clear * - hd hze_ec1 heb0_0 hec0_1; omega
      have hptz := hpt z_e.val z_e.isLt; simp only [hds_0, hde_0, ite_self] at hptz
      have hz_b3 := (hoth3 z_e hze_ne_u).1
      have hz_ble := hb_dom _ (List.getElem_mem (n := z_e.val + 1) (by clear * - z_e hbfl; omega))
      have hz_di_rng : di[z_e.val]'(hdil.symm ▸ z_e.isLt) = 1 ∨ di[z_e.val]'(hdil.symm ▸ z_e.isLt) = 2 := by
        clear * - hptz hz_b3 hz_ble hb0_4 hze_eb0; omega
      let eci1 := eci.set z_e.val 0
      have heci1_l : eci1.length = M - 1 := by simp only [eci1, List.length_set, hecl]
      have heci1_s : eci1.sum + eci[z_e.val]'(hecl.symm ▸ z_e.isLt) = eci.sum + 0 :=
        hsum_set eci z_e.val (by clear * - z_e hecl; omega) 0
      have heci1_u : eci1[u.val]'(heci1_l.symm ▸ u.isLt) = 0 := by
        simp only [eci1, List.getElem_set_ne (fun h => hze_ne_u (Fin.ext h))]; exact hec_u0
      rcases hz_di_rng with hdi1 | hdi2
      · let eci' := eci1.set u.val 1
        have heci'_l : eci'.length = M - 1 := by simp only [eci', List.length_set, heci1_l]
        have heci'_s : eci'.sum + eci1[u.val]'(heci1_l.symm ▸ u.isLt) = eci1.sum + 1 :=
          hsum_set eci1 u.val (heci1_l.symm ▸ u.isLt) 1
        exact hclose_c_swap z_e hze_ne_u 1 1 eci' heci'_l
          (by clear * - heci'_s heci1_s heci1_u hect hec0_1 hze_ec1; omega)
          (by clear * - hde_0 hdi1; omega) (by clear * - hc0e hd00_1 hde_0 hec0_1; omega)
          (fun i hi hiu hiv => ⟨by simp [hde_0], by simp only [eci', eci1, List.getElem_set_ne (Ne.symm hiu), List.getElem_set_ne (Ne.symm hiv)]⟩)
          (by simp only [eci', List.getElem_set_self]; clear * - hptz hdi1 hze_ec1; omega)
          (by clear * - hptz hdi1 hze_eb0; omega)
          (by simp only [eci', eci1, List.getElem_set_ne (fun h => hze_ne_u (Fin.ext h.symm)), List.getElem_set_self]) (Or.inl le_rfl)
      · let eci' := eci1.set u.val 2
        have heci'_l : eci'.length = M - 1 := by simp only [eci', List.length_set, heci1_l]
        have heci'_s : eci'.sum + eci1[u.val]'(heci1_l.symm ▸ u.isLt) = eci1.sum + 2 :=
          hsum_set eci1 u.val (heci1_l.symm ▸ u.isLt) 2
        exact hclose_c_swap z_e hze_ne_u 2 0 eci' heci'_l
          (by clear * - heci'_s heci1_s heci1_u hect hec0_1 hze_ec1; omega)
          (by clear * - hde_0 hdi2; omega) (by clear * - hc0e hd00_1 hde_0 hec0_1; omega)
          (fun i hi hiu hiv => ⟨by simp [hde_0], by simp only [eci', eci1, List.getElem_set_ne (Ne.symm hiu), List.getElem_set_ne (Ne.symm hiv)]⟩)
          (by simp only [eci', List.getElem_set_self]; clear * - hptz hdi2 hze_ec1; omega)
          (by clear * - hptz hdi2 hze_eb0; omega)
          (by simp only [eci', eci1, List.getElem_set_ne (fun h => hze_ne_u (Fin.ext h.symm)), List.getElem_set_self])
          (Or.inr (by simp only [eci', List.getElem_set_self]; omega))
    · push Not at heci_ex
      have heci_z : ∀ i (hi : i < M - 1), eci[i]'(hecl.symm ▸ hi) = 0 := fun i hi => by
        have := heci_ex ⟨i, hi⟩; dsimp only at this; clear * - this; omega
      by_cases hc1_2 : c₁ = 2
      · have hptw := hpt w_e.val w_e.isLt; simp only [hds_0, hde_0, ite_self] at hptw
        have hw_c3 := (hoth3 w_e hwe_ne_u).2
        have hw_ble := hb_dom _ (List.getElem_mem (n := w_e.val + 1) (by clear * - w_e hbfl; omega))
        have hw_ec0 := heci_z w_e.val w_e.isLt
        have hw_eb1 := hebi_le1 w_e
        have hdi_w1 : di[w_e.val]'(hdil.symm ▸ w_e.isLt) = 1 := by
          clear * - hptw hw_c3 hw_ble hb0_4 hw_ec0 hwe_1 hw_eb1; omega
        exact hclose_c_swap w_e hwe_ne_u 1 ec0 eci hecl hect
          (by clear * - hde_0 hdi_w1; omega) (by clear * - hc0e hd00_1 hde_0; omega)
          (fun i hi _ _ => ⟨by simp [hde_0], rfl⟩)
          (by clear * - hptw hdi_w1 hw_ec0 hec_u0; omega)
          (by clear * - hptw hdi_w1; omega) hw_ec0 (Or.inl hec0_pos)
      · have hc1_1 : c₁ = 1 := by clear * - hc1 hc1_2 hsum_bc hb1; omega
        have hebi_oth : ∀ k : Fin (M - 1), k ≠ w_e → ebi[k.val]'(hebl.symm ▸ k.isLt) = 0 := fun k hkw => by
          have hof : ebi = List.ofFn (fun r : Fin (M - 1) => ebi[r.val]'(hebl.symm ▸ r.isLt)) := by
            apply List.ext_getElem (by simp [hebl]); intro i hi _; simp
          have h2s : ebi[w_e.val]'(hebl.symm ▸ w_e.isLt) + ebi[k.val]'(hebl.symm ▸ k.isLt) ≤ ebi.sum := by
            have hsum_of : ebi.sum = (List.ofFn (fun r : Fin (M - 1) => ebi[r.val]'(hebl.symm ▸ r.isLt))).sum := congrArg List.sum hof
            rw [hsum_of, List.sum_ofFn]
            have hle := Finset.sum_le_sum_of_subset (f := fun r : Fin (M - 1) => ebi[r.val]'(hebl.symm ▸ r.isLt))
              (Finset.subset_univ ({w_e, k} : Finset (Fin (M - 1))))
            rw [Finset.sum_pair hkw.symm] at hle; exact hle
          clear * - h2s hwe_1 hebt hc1_1; omega
        have hv_ex : ∃ v : Fin (M - 1), v ≠ u ∧ v ≠ w_e := by
          by_cases h0 : (0 : ℕ) ≠ u.val ∧ (0 : ℕ) ≠ w_e.val
          · exact ⟨⟨0, by clear * - hM4; omega⟩, fun h => h0.1 (congrArg Fin.val h), fun h => h0.2 (congrArg Fin.val h)⟩
          · by_cases h1 : (1 : ℕ) ≠ u.val ∧ (1 : ℕ) ≠ w_e.val
            · exact ⟨⟨1, by clear * - hM4; omega⟩, fun h => h1.1 (congrArg Fin.val h), fun h => h1.2 (congrArg Fin.val h)⟩
            · refine ⟨⟨2, by clear * - hM4; omega⟩, fun h => ?_, fun h => ?_⟩ <;>
                (have hv := congrArg Fin.val h; dsimp only at hv; clear * - h0 h1 hv; omega)
        rcases hv_ex with ⟨v, hvu, hvwe⟩
        have hptv := hpt v.val v.isLt; simp only [hds_0, hde_0, ite_self] at hptv
        have hv_c3 := (hoth3 v hvu).2
        have hv_ble := hb_dom _ (List.getElem_mem (n := v.val + 1) (by clear * - v hbfl; omega))
        have hv_ec0 := heci_z v.val v.isLt
        have hv_eb0 := hebi_oth v hvwe
        have hv_di_rng : di[v.val]'(hdil.symm ▸ v.isLt) = 1 ∨ di[v.val]'(hdil.symm ▸ v.isLt) = 2 := by
          clear * - hptv hv_c3 hv_ble hb0_4 hv_ec0 hv_eb0; omega
        rcases hv_di_rng with hdi1 | hdi2
        · exact hclose_c_swap v hvu 1 ec0 eci hecl hect
            (by clear * - hde_0 hdi1; omega) (by clear * - hc0e hd00_1 hde_0; omega)
            (fun i hi _ _ => ⟨by simp [hde_0], rfl⟩)
            (by clear * - hptv hdi1 hv_ec0 hec_u0; omega)
            (by clear * - hptv hdi1 hv_eb0; omega) hv_ec0 (Or.inl hec0_pos)
        · let eci' := eci.set u.val 1
          have heci'_l : eci'.length = M - 1 := by simp only [eci', List.length_set, hecl]
          have heci'_s : eci'.sum + eci[u.val]'(hecl.symm ▸ u.isLt) = eci.sum + 1 :=
            hsum_set eci u.val (by clear * - u hecl; omega) 1
          exact hclose_c_swap v hvu 2 (ec0 - 1) eci' heci'_l
            (by clear * - heci'_s hect hec0_pos hec_u0; omega)
            (by clear * - hde_0 hdi2; omega) (by clear * - hc0e hd00_1 hde_0 hec0_pos; omega)
            (fun i hi hiu _ => ⟨by simp [hde_0], by simp only [eci', List.getElem_set_ne (Ne.symm hiu)]⟩)
            (by simp only [eci', List.getElem_set_self]; clear * - hptv hdi2 hv_ec0; omega)
            (by clear * - hptv hdi2 hv_eb0; omega)
            (by simp only [eci', List.getElem_set_ne (fun h => hvu (Fin.ext h.symm))]; exact hv_ec0)
            (Or.inr (by simp only [eci', List.getElem_set_self]; omega))


private lemma s5_F3A_dm2_deg2_both_swap_c4 {d M p q t sr b₁ c₁ d00 ds de eb0 ec0 : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hdt : d00 + ds + de + di.sum = sr)
    (hb0e : 3 + d00 + ds + eb0 = (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg)
    (hc0e : 3 + d00 + de + ec0 = (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) =
        (bf[i + 1]'(s5_succ_lt hbfl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) =
        (cf[i + 1]'(s5_succ_lt hcfl hi)).deg)
    (hebt : eb0 + ebi.sum = c₁) (hect : ec0 + eci.sum = b₁)
    (hdom_d00 : 0 < d00 → ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hd00_pos : 0 < d00) (u : Fin (M - 1))
    (hbu2 : (bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).deg = 2)
    (hcu2 : (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).deg = 2)
    (hsum_bc : b₁ + c₁ ≤ 3) (hW0_pos : 1 ≤ eb0 + ec0)
    (hcost_oth : ∀ w : Fin (M - 1), w ≠ u →
      1 + ((bf[w.val + 1]'(s5_succ_lt hbfl w.isLt)).dF + (cf[w.val + 1]'(s5_succ_lt hcfl w.isLt)).dF) + (b₁ + c₁) ≤ (t - M) + q - 1 ∧
      1 + ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[w.val + 1]'(s5_succ_lt hcfl w.isLt)).dF) + b₁ ≤ (t - M) + q - 1 ∧
      1 + ((bf[w.val + 1]'(s5_succ_lt hbfl w.isLt)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) + c₁ ≤ (t - M) + q - 1)
    (hoth3 : ∀ v : Fin (M - 1), v ≠ u →
      3 ≤ (bf[v.val + 1]'(s5_succ_lt hbfl v.isLt)).deg ∧ 3 ≤ (cf[v.val + 1]'(s5_succ_lt hcfl v.isLt)).deg)
    (hc4 : (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ 4)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hM3 : 3 ≤ M := by clear * - hM4; omega
  have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
      (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
    intro L; induction L with | nil => intro _ h; simp at h | cons a r ih =>
      intro idx hidx val; cases idx with | zero => simp; omega | succ k =>
        have h := ih k (by simp at hidx; clear * - hidx; omega) val
        simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
  have hptu := hpt u.val u.isLt
  have hdi_u0 : di[u.val]'(hdil.symm ▸ u.isLt) = 0 := by clear * - hptu hbu2; omega
  have heb_u0 : ebi[u.val]'(hebl.symm ▸ u.isLt) = 0 := by clear * - hptu hbu2; omega
  have hec_u0 : eci[u.val]'(hecl.symm ▸ u.isLt) = 0 := by clear * - hptu hcu2; omega
  have hd00_1 : d00 = 1 := by clear * - hd00_pos hc0e hc4; omega
  have hde_0 : de = 0 := by clear * - hd00_pos hc0e hc4; omega
  have hec0_0 : ec0 = 0 := by clear * - hd00_pos hc0e hc4; omega
  have hc0_4 : (cf[0]'(s5_lt0_len4 hcfl hM4)).deg = 4 := by clear * - hd00_pos hc0e hc4; omega
  have heb0_pos : 1 ≤ eb0 := by clear * - hW0_pos hec0_0; omega
  have hex_we : ∃ w_e : Fin (M - 1), 1 ≤ eci[w_e.val]'(hecl.symm ▸ w_e.isLt) := by
    by_contra hall0; push Not at hall0
    have hz : eci.sum = 0 := List.sum_eq_zero (fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      have := hall0 ⟨i, by clear * - hi hecl; omega⟩; dsimp only at this; clear * - this; omega)
    clear * - hz hect hec0_0 hb1; omega
  rcases hex_we with ⟨w_e, hwe_1⟩
  have hwe_ne_u : w_e ≠ u := fun h => by subst h; clear * - hwe_1 hec_u0; omega
  have heci_le1 : ∀ k : Fin (M - 1), eci[k.val]'(hecl.symm ▸ k.isLt) ≤ 1 := fun k => by
    by_cases hb1_2 : b₁ = 2
    · have hc1_1 : c₁ = 1 := by clear * - hb1_2 hsum_bc hc1; omega
      have heb0_1 : eb0 = 1 := by clear * - heb0_pos hebt hc1_1; omega
      have hd := hdom_d00 hd00_pos k.val k.isLt; clear * - hd hec0_0 heb0_1; omega
    · have hle := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := k.val) (by clear * - k hecl; omega))
      clear * - hle hect hb1 hb1_2 hsum_bc hc1; omega
  have hclose_b_swap : ∀ (v : Fin (M - 1)) (hvu : v ≠ u) (ds' eb0' : ℕ) (ebi' : List ℕ)
      (hebl' : ebi'.length = M - 1), eb0' + ebi'.sum = c₁ →
      ds' + 1 = 1 + ds + di[v.val]'(hdil.symm ▸ v.isLt) →
      3 + ds' + eb0' = (bf[0]'(s5_lt0_len4 hbfl hM4)).deg →
      (∀ i (hi : i < M - 1), i ≠ u.val → i ≠ v.val →
        (if i = js.val then ds else 0) = 0 ∧ ebi'[i]'(hebl'.symm ▸ hi) = ebi[i]'(hebl.symm ▸ hi)) →
      2 + 1 + ebi'[u.val]'(hebl'.symm ▸ u.isLt) = (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).deg →
      2 + ds' + eci[v.val]'(hecl.symm ▸ v.isLt) = (cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).deg →
      ebi'[v.val]'(hebl'.symm ▸ v.isLt) = 0 →
      (1 ≤ eb0' ∨ 1 ≤ ebi'[u.val]'(hebl'.symm ▸ u.isLt)) →
      S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
    intro v hvu ds' eb0' ebi' hebl' hebt' hsum_d hb0' hoth_e hbu' hcv' hebv' hsep_b
    have hne_val : v.val ≠ u.val := fun h => hvu (Fin.ext h)
    let b_sw := bf.swap (u.val + 1) (v.val + 1)
    have hbsw_l : b_sw.length = M := by simp [b_sw, hbfl]
    have hbsw_ms : (b_sw : Multiset S5Item) = (bf : Multiset S5Item) := Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
    have hbsw_0 : b_sw[0]'(by clear * - hM4 hbsw_l; omega) = bf[0]'(s5_lt0_len4 hbfl hM4) :=
      List.getElem_swap_of_ne (by omega) (by omega) _
    have hbsw_u : b_sw[u.val + 1]'(by clear * - u hbsw_l; omega) = bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt) := by rw [List.getElem_swap_left]; rw [dif_pos (by omega)]
    have hbsw_v : b_sw[v.val + 1]'(by clear * - v hbsw_l; omega) = bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt) := by rw [List.getElem_swap_right]; rw [dif_pos (by omega)]
    have hbsw_o : ∀ i (hi : i < M), i ≠ u.val + 1 → i ≠ v.val + 1 →
        b_sw[i]'(by clear * - hi hbsw_l; omega) = bf[i]'(by clear * - hi hbfl; omega) := fun i hi h1 h2 =>
      List.getElem_swap_of_ne h1 h2 _
    let di' := di.set v.val 0
    have hdi'_s : di'.sum + di[v.val]'(hdil.symm ▸ v.isLt) = di.sum + 0 :=
      hsum_set di v.val (by clear * - v hdil; omega) 0
    have hms_df : s5ItemsDF b_sw = s5ItemsDF bf := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbsw_ms
    have hms_ds : s5ItemsDS b_sw = s5ItemsDS bf := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbsw_ms
    have hms_wm : s5ItemsWMs b_sw = s5ItemsWMs bf := by simpa [s5ItemsWMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbsw_ms
    have hms_be : s5ItemsBExt b_sw = s5ItemsBExt bf := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbsw_ms
    have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt bf := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbsw_ms
    rw [← hbsw_ms]
    exact s5_originA1_Dm2_core (d_00 := 0) (d_start := ds') (d_end := 1) (eb0 := eb0') (ec0 := 0)
      hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_sw cf hbsw_l hcfl
      (fun it hit => hbf_all it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) hcf_all
      (fun it hit => h2_b it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) h2_c
      v u di' ebi' eci (by simp [di', hdil]) hebl' hecl
      (by clear * - hdt hd00_1 hde_0 hdi'_s hsum_d; omega)
      (by rw [hbsw_0]; clear * - hb0'; omega) (by clear * - hc0_4; omega)
      (fun i hi => by
        by_cases hiu : i = u.val
        · subst hiu; rw [hbsw_u]
          simp only [di', List.getElem_set_ne hne_val, hdi_u0, hec_u0, show (u.val = v.val) = False from by simp [Ne.symm hne_val], ↓reduceIte]
          exact ⟨by clear * - hbu'; omega, by clear * - hcu2; omega⟩
        · by_cases hiv : i = v.val
          · subst hiv; rw [hbsw_v]
            simp only [di', List.getElem_set_self, show (v.val = u.val) = False from by simp [hne_val], ↓reduceIte]
            exact ⟨by clear * - hebv' hbu2; omega, by clear * - hcv'; omega⟩
          · rw [hbsw_o (i + 1) (by clear * - hi; omega) (by clear * - hiu; omega) (by clear * - hiv; omega)]
            have h := hpt i hi; have ho := hoth_e i hi hiu hiv
            simp only [di', List.getElem_set_ne (Ne.symm hiv), hiu, hiv, ↓reduceIte]
            simp only [hde_0, ite_self, ho.1] at h
            exact ⟨by rw [ho.2]; clear * - h; omega, by clear * - h; omega⟩)
      hebt' (by clear * - hect hec0_0; omega) (fun _ _ => hvu) (by rw [hms_df]; exact hsum_f)
      (fun w => by
        by_cases hwu : w = u
        · subst w; rw [hbsw_u]; have hc := (hcost_oth v hvu).2.2
          have hle := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (by clear * - u hebl'; omega))
          clear * - hc hec_u0 hle hebt'; omega
        · by_cases hwv : w = v
          · subst w; rw [hbsw_v]; have hc := (hcost_oth v hvu).2.1
            have hle := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := v.val) (by clear * - v hecl; omega))
            clear * - hc hebv' hle hect; omega
          · rw [hbsw_o (w.val + 1) (by clear * - w; omega) (fun h => hwu (Fin.ext (by clear * - h; omega))) (fun h => hwv (Fin.ext (by clear * - h; omega)))]
            have hc := (hcost_oth w hwu).1
            have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := w.val) (by clear * - w hebl'; omega))
            have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := w.val) (by clear * - w hecl; omega))
            clear * - hc h1 h2 hebt' hect; omega)
      (by rcases hsep_b with h1 | h2
          · exact Or.inl (by clear * - h1; omega)
          · exact Or.inr ⟨w_e, u, hwe_ne_u, by clear * - hwe_1; omega, by clear * - h2; omega⟩)
      (Or.inl rfl) (by rw [hms_ds]; exact hd)
  by_cases hds : 0 < ds
  · have hjs_ne_u : js ≠ u := fun h => by subst h; simp only [↓reduceIte] at hptu; clear * - hptu hcu2 hds; omega
    have hptjs := hpt js.val js.isLt; simp only [↓reduceIte, hde_0, ite_self] at hptjs
    have hjs_b3 := (hoth3 js hjs_ne_u).1
    have hjs_cle := hc_dom _ (List.getElem_mem (n := js.val + 1) (by clear * - js hcfl; omega))
    by_cases hjs_eb0 : ebi[js.val]'(hebl.symm ▸ js.isLt) = 0
    · have hds_1 : ds = 1 := by clear * - hptjs hjs_b3 hjs_cle hc0_4 hjs_eb0 hds; omega
      have hdi_js1 : di[js.val]'(hdil.symm ▸ js.isLt) = 1 := by clear * - hptjs hjs_b3 hjs_cle hc0_4 hjs_eb0 hds; omega
      have hec_js0 : eci[js.val]'(hecl.symm ▸ js.isLt) = 0 := by clear * - hptjs hjs_b3 hjs_cle hc0_4 hjs_eb0 hds; omega
      exact hclose_b_swap js hjs_ne_u 2 eb0 ebi hebl hebt
        (by clear * - hds_1 hdi_js1; omega) (by clear * - hb0e hd00_1 hds_1; omega)
        (fun i hi _ hiv => ⟨by rw [if_neg hiv], rfl⟩)
        (by clear * - hptjs hdi_js1 hjs_eb0 heb_u0; omega)
        (by clear * - hptjs hdi_js1 hds_1 hec_js0; omega) hjs_eb0 (Or.inl heb0_pos)
    · have hjs_eb_le := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := js.val) (by clear * - js hebl; omega))
      have hjs_eb1 : ebi[js.val]'(hebl.symm ▸ js.isLt) = 1 := by clear * - hjs_eb0 hjs_eb_le hebt heb0_pos hsum_bc hb1; omega
      have heb0_1 : eb0 = 1 := by clear * - hjs_eb1 hjs_eb_le hebt heb0_pos hsum_bc hb1; omega
      have hjs_ec0 : eci[js.val]'(hecl.symm ▸ js.isLt) = 0 := by
        have hd := hdom_d00 hd00_pos js.val js.isLt; clear * - hd hjs_eb1 hec0_0 heb0_1; omega
      have hdi_rng : di[js.val]'(hdil.symm ▸ js.isLt) = 0 ∨ di[js.val]'(hdil.symm ▸ js.isLt) = 1 := by
        clear * - hptjs hjs_cle hc0_4 hds hjs_ec0; omega
      rcases hdi_rng with hdi0 | hdi1
      · let ebi' := ebi.set js.val 0
        have hebi'_l : ebi'.length = M - 1 := by simp only [ebi', List.length_set, hebl]
        have hebi'_s : ebi'.sum + ebi[js.val]'(hebl.symm ▸ js.isLt) = ebi.sum + 0 :=
          hsum_set ebi js.val (by clear * - js hebl; omega) 0
        exact hclose_b_swap js hjs_ne_u ds 2 ebi' hebi'_l
          (by clear * - hebi'_s hebt heb0_1 hjs_eb1; omega)
          (by clear * - hdi0; omega) (by clear * - hb0e hd00_1 heb0_1; omega)
          (fun i hi _ hiv => ⟨by rw [if_neg hiv], by simp only [ebi', List.getElem_set_ne (Ne.symm hiv)]⟩)
          (by simp only [ebi', List.getElem_set_ne (fun h => hjs_ne_u (Fin.ext h))]; clear * - hptjs hdi0 hjs_eb1 heb_u0; omega)
          (by clear * - hptjs hdi0 hjs_ec0; omega)
          (by simp only [ebi', List.getElem_set_self]) (Or.inl (by omega))
      · have hds_1 : ds = 1 := by clear * - hptjs hjs_cle hc0_4 hds hdi1 hjs_ec0; omega
        let ebi1 := ebi.set js.val 0
        have hebi1_l : ebi1.length = M - 1 := by simp only [ebi1, List.length_set, hebl]
        have hebi1_s : ebi1.sum + ebi[js.val]'(hebl.symm ▸ js.isLt) = ebi.sum + 0 :=
          hsum_set ebi js.val (by clear * - js hebl; omega) 0
        let ebi' := ebi1.set u.val 1
        have hebi'_l : ebi'.length = M - 1 := by simp only [ebi', List.length_set, hebi1_l]
        have hebi'_s : ebi'.sum + ebi1[u.val]'(hebi1_l.symm ▸ u.isLt) = ebi1.sum + 1 :=
          hsum_set ebi1 u.val (hebi1_l.symm ▸ u.isLt) 1
        have hebi1_u : ebi1[u.val]'(hebi1_l.symm ▸ u.isLt) = 0 := by
          simp only [ebi1, List.getElem_set_ne (fun h => hjs_ne_u (Fin.ext h))]; exact heb_u0
        exact hclose_b_swap js hjs_ne_u 2 1 ebi' hebi'_l
          (by clear * - hebi'_s hebi1_s hebi1_u hebt heb0_1 hjs_eb1; omega)
          (by clear * - hds_1 hdi1; omega) (by clear * - hb0e hd00_1 hds_1 heb0_1; omega)
          (fun i hi hiu hiv => ⟨by rw [if_neg hiv], by simp only [ebi', ebi1, List.getElem_set_ne (Ne.symm hiu), List.getElem_set_ne (Ne.symm hiv)]⟩)
          (by simp only [ebi', List.getElem_set_self]; clear * - hptjs hdi1 hjs_eb1; omega)
          (by clear * - hptjs hdi1 hds_1 hjs_ec0; omega)
          (by simp only [ebi', ebi1, List.getElem_set_ne (fun h => hjs_ne_u (Fin.ext h.symm)), List.getElem_set_self]) (Or.inl le_rfl)
  · have hds_0 : ds = 0 := by clear * - hds; omega
    by_cases hebi_ex : ∃ z_e : Fin (M - 1), 1 ≤ ebi[z_e.val]'(hebl.symm ▸ z_e.isLt)
    · rcases hebi_ex with ⟨z_e, hze_pos⟩
      have hze_ne_u : z_e ≠ u := fun h => by subst h; clear * - hze_pos heb_u0; omega
      have hze_le := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := z_e.val) (by clear * - z_e hebl; omega))
      have hze_eb1 : ebi[z_e.val]'(hebl.symm ▸ z_e.isLt) = 1 := by clear * - hze_pos hze_le hebt heb0_pos hsum_bc hb1; omega
      have heb0_1 : eb0 = 1 := by clear * - hze_eb1 hze_le hebt heb0_pos hsum_bc hb1; omega
      have hze_ec0 : eci[z_e.val]'(hecl.symm ▸ z_e.isLt) = 0 := by
        have hd := hdom_d00 hd00_pos z_e.val z_e.isLt; clear * - hd hze_eb1 hec0_0 heb0_1; omega
      have hptz := hpt z_e.val z_e.isLt; simp only [hds_0, hde_0, ite_self] at hptz
      have hz_c3 := (hoth3 z_e hze_ne_u).2
      have hz_cle := hc_dom _ (List.getElem_mem (n := z_e.val + 1) (by clear * - z_e hcfl; omega))
      have hz_di_rng : di[z_e.val]'(hdil.symm ▸ z_e.isLt) = 1 ∨ di[z_e.val]'(hdil.symm ▸ z_e.isLt) = 2 := by
        clear * - hptz hz_c3 hz_cle hc0_4 hze_ec0; omega
      let ebi1 := ebi.set z_e.val 0
      have hebi1_l : ebi1.length = M - 1 := by simp only [ebi1, List.length_set, hebl]
      have hebi1_s : ebi1.sum + ebi[z_e.val]'(hebl.symm ▸ z_e.isLt) = ebi.sum + 0 :=
        hsum_set ebi z_e.val (by clear * - z_e hebl; omega) 0
      have hebi1_u : ebi1[u.val]'(hebi1_l.symm ▸ u.isLt) = 0 := by
        simp only [ebi1, List.getElem_set_ne (fun h => hze_ne_u (Fin.ext h))]; exact heb_u0
      rcases hz_di_rng with hdi1 | hdi2
      · let ebi' := ebi1.set u.val 1
        have hebi'_l : ebi'.length = M - 1 := by simp only [ebi', List.length_set, hebi1_l]
        have hebi'_s : ebi'.sum + ebi1[u.val]'(hebi1_l.symm ▸ u.isLt) = ebi1.sum + 1 :=
          hsum_set ebi1 u.val (hebi1_l.symm ▸ u.isLt) 1
        exact hclose_b_swap z_e hze_ne_u 1 1 ebi' hebi'_l
          (by clear * - hebi'_s hebi1_s hebi1_u hebt heb0_1 hze_eb1; omega)
          (by clear * - hds_0 hdi1; omega) (by clear * - hb0e hd00_1 hds_0 heb0_1; omega)
          (fun i hi hiu hiv => ⟨by simp [hds_0], by simp only [ebi', ebi1, List.getElem_set_ne (Ne.symm hiu), List.getElem_set_ne (Ne.symm hiv)]⟩)
          (by simp only [ebi', List.getElem_set_self]; clear * - hptz hdi1 hze_eb1; omega)
          (by clear * - hptz hdi1 hze_ec0; omega)
          (by simp only [ebi', ebi1, List.getElem_set_ne (fun h => hze_ne_u (Fin.ext h.symm)), List.getElem_set_self]) (Or.inl le_rfl)
      · let ebi' := ebi1.set u.val 2
        have hebi'_l : ebi'.length = M - 1 := by simp only [ebi', List.length_set, hebi1_l]
        have hebi'_s : ebi'.sum + ebi1[u.val]'(hebi1_l.symm ▸ u.isLt) = ebi1.sum + 2 :=
          hsum_set ebi1 u.val (hebi1_l.symm ▸ u.isLt) 2
        exact hclose_b_swap z_e hze_ne_u 2 0 ebi' hebi'_l
          (by clear * - hebi'_s hebi1_s hebi1_u hebt heb0_1 hze_eb1; omega)
          (by clear * - hds_0 hdi2; omega) (by clear * - hb0e hd00_1 hds_0 heb0_1; omega)
          (fun i hi hiu hiv => ⟨by simp [hds_0], by simp only [ebi', ebi1, List.getElem_set_ne (Ne.symm hiu), List.getElem_set_ne (Ne.symm hiv)]⟩)
          (by simp only [ebi', List.getElem_set_self]; clear * - hptz hdi2 hze_eb1; omega)
          (by clear * - hptz hdi2 hze_ec0; omega)
          (by simp only [ebi', ebi1, List.getElem_set_ne (fun h => hze_ne_u (Fin.ext h.symm)), List.getElem_set_self])
          (Or.inr (by simp only [ebi', List.getElem_set_self]; omega))
    · push Not at hebi_ex
      have hebi_z : ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) = 0 := fun i hi => by
        have := hebi_ex ⟨i, hi⟩; dsimp only at this; clear * - this; omega
      by_cases hb1_2 : b₁ = 2
      · have hptw := hpt w_e.val w_e.isLt; simp only [hds_0, hde_0, ite_self] at hptw
        have hw_b3 := (hoth3 w_e hwe_ne_u).1
        have hw_cle := hc_dom _ (List.getElem_mem (n := w_e.val + 1) (by clear * - w_e hcfl; omega))
        have hw_eb0 := hebi_z w_e.val w_e.isLt
        have hw_ec1 := heci_le1 w_e
        have hdi_w1 : di[w_e.val]'(hdil.symm ▸ w_e.isLt) = 1 := by
          clear * - hptw hw_b3 hw_cle hc0_4 hw_eb0 hwe_1 hw_ec1; omega
        exact hclose_b_swap w_e hwe_ne_u 1 eb0 ebi hebl hebt
          (by clear * - hds_0 hdi_w1; omega) (by clear * - hb0e hd00_1 hds_0; omega)
          (fun i hi _ _ => ⟨by simp [hds_0], rfl⟩)
          (by clear * - hptw hdi_w1 hw_eb0 heb_u0; omega)
          (by clear * - hptw hdi_w1; omega) hw_eb0 (Or.inl heb0_pos)
      · have hb1_1 : b₁ = 1 := by clear * - hb1 hb1_2 hsum_bc hc1; omega
        have heci_oth : ∀ k : Fin (M - 1), k ≠ w_e → eci[k.val]'(hecl.symm ▸ k.isLt) = 0 := fun k hkw => by
          have hof : eci = List.ofFn (fun r : Fin (M - 1) => eci[r.val]'(hecl.symm ▸ r.isLt)) := by
            apply List.ext_getElem (by simp [hecl]); intro i hi _; simp
          have h2s : eci[w_e.val]'(hecl.symm ▸ w_e.isLt) + eci[k.val]'(hecl.symm ▸ k.isLt) ≤ eci.sum := by
            have hsum_of : eci.sum = (List.ofFn (fun r : Fin (M - 1) => eci[r.val]'(hecl.symm ▸ r.isLt))).sum := congrArg List.sum hof
            rw [hsum_of, List.sum_ofFn]
            have hle := Finset.sum_le_sum_of_subset (f := fun r : Fin (M - 1) => eci[r.val]'(hecl.symm ▸ r.isLt))
              (Finset.subset_univ ({w_e, k} : Finset (Fin (M - 1))))
            rw [Finset.sum_pair hkw.symm] at hle; exact hle
          clear * - h2s hwe_1 hect hb1_1; omega
        have hv_ex : ∃ v : Fin (M - 1), v ≠ u ∧ v ≠ w_e := by
          by_cases h0 : (0 : ℕ) ≠ u.val ∧ (0 : ℕ) ≠ w_e.val
          · exact ⟨⟨0, by clear * - hM4; omega⟩, fun h => h0.1 (congrArg Fin.val h), fun h => h0.2 (congrArg Fin.val h)⟩
          · by_cases h1 : (1 : ℕ) ≠ u.val ∧ (1 : ℕ) ≠ w_e.val
            · exact ⟨⟨1, by clear * - hM4; omega⟩, fun h => h1.1 (congrArg Fin.val h), fun h => h1.2 (congrArg Fin.val h)⟩
            · refine ⟨⟨2, by clear * - hM4; omega⟩, fun h => ?_, fun h => ?_⟩ <;>
                (have hv := congrArg Fin.val h; dsimp only at hv; clear * - h0 h1 hv; omega)
        rcases hv_ex with ⟨v, hvu, hvwe⟩
        have hptv := hpt v.val v.isLt; simp only [hds_0, hde_0, ite_self] at hptv
        have hv_b3 := (hoth3 v hvu).1
        have hv_cle := hc_dom _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcfl; omega))
        have hv_eb0 := hebi_z v.val v.isLt
        have hv_ec0 := heci_oth v hvwe
        have hv_di_rng : di[v.val]'(hdil.symm ▸ v.isLt) = 1 ∨ di[v.val]'(hdil.symm ▸ v.isLt) = 2 := by
          clear * - hptv hv_b3 hv_cle hc0_4 hv_eb0 hv_ec0; omega
        rcases hv_di_rng with hdi1 | hdi2
        · exact hclose_b_swap v hvu 1 eb0 ebi hebl hebt
            (by clear * - hds_0 hdi1; omega) (by clear * - hb0e hd00_1 hds_0; omega)
            (fun i hi _ _ => ⟨by simp [hds_0], rfl⟩)
            (by clear * - hptv hdi1 hv_eb0 heb_u0; omega)
            (by clear * - hptv hdi1 hv_ec0; omega) hv_eb0 (Or.inl heb0_pos)
        · let ebi' := ebi.set u.val 1
          have hebi'_l : ebi'.length = M - 1 := by simp only [ebi', List.length_set, hebl]
          have hebi'_s : ebi'.sum + ebi[u.val]'(hebl.symm ▸ u.isLt) = ebi.sum + 1 :=
            hsum_set ebi u.val (by clear * - u hebl; omega) 1
          exact hclose_b_swap v hvu 2 (eb0 - 1) ebi' hebi'_l
            (by clear * - hebi'_s hebt heb0_pos heb_u0; omega)
            (by clear * - hds_0 hdi2; omega) (by clear * - hb0e hd00_1 hds_0 heb0_pos; omega)
            (fun i hi hiu _ => ⟨by simp [hds_0], by simp only [ebi', List.getElem_set_ne (Ne.symm hiu)]⟩)
            (by simp only [ebi', List.getElem_set_self]; clear * - hptv hdi2 hv_eb0; omega)
            (by clear * - hptv hdi2 hv_ec0; omega)
            (by simp only [ebi', List.getElem_set_ne (fun h => hvu (Fin.ext h.symm))]; exact hv_eb0)
            (Or.inr (by simp only [ebi', List.getElem_set_self]; omega))


private lemma s5_F3A_dm2_deg2_both_swap {d M p q t sr b₁ c₁ d00 ds de eb0 ec0 : ℕ}
    (hM4 : 4 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg)
    (hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hdt : d00 + ds + de + di.sum = sr)
    (hb0e : 3 + d00 + ds + eb0 = (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg)
    (hc0e : 3 + d00 + de + ec0 = (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) =
        (bf[i + 1]'(s5_succ_lt hbfl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) =
        (cf[i + 1]'(s5_succ_lt hcfl hi)).deg)
    (hebt : eb0 + ebi.sum = c₁) (hect : ec0 + eci.sum = b₁)
    (hne : 0 < ds → 0 < de → js ≠ je)
    (hdom_d00 : 0 < d00 → ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hd00_pos : 0 < d00) (u : Fin (M - 1))
    (hbu2 : (bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).deg = 2)
    (hcu2 : (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).deg = 2)
    (hB2u : 2 * (bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF ≤ s5ItemsDF bf + 2)
    (hC2u : 2 * (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF ≤ s5ItemsDF cf + 2)
    (hbig : 2 * ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) >
      s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁))
    (h4 : (bf[0]'(s5g_lt0_ge4 hbfl hM4)).deg ≤ 4 ∨ (cf[0]'(s5g_lt0_ge4 hcfl hM4)).deg ≤ 4)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hM3 : 3 ≤ M := by clear * - hM4; omega
  let Bu := (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF
  let Cu := (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF
  have hBu_le : Bu ≤ s5ItemsDF bf := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
  have hCu_le : Cu ≤ s5ItemsDF cf := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
  have hsum_bc : b₁ + c₁ ≤ 3 := by clear * - hB2u hC2u hbig; omega
  have hBu_lb : s5ItemsDF bf + 1 ≤ 2 * Bu := by clear * - hC2u hbig hb1 hc1; omega
  have hCu_lb : s5ItemsDF cf + 1 ≤ 2 * Cu := by clear * - hB2u hbig hb1 hc1; omega
  have hsum_dF2 : ∀ (L : List S5Item) (hL : L.length = M) (i j : Fin (M - 1)), i ≠ j →
      (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF + (L[j.val + 1]'(s5_lt_succ_len hL j.isLt)).dF ≤ s5ItemsDF L := fun L hL i j hij => by
    have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro k hk _; simp
    dsimp only [s5ItemsDF]; rw [h1]
    have hne_f : (⟨i.val + 1, by clear * - i; omega⟩ : Fin M) ≠ ⟨j.val + 1, by clear * - j; omega⟩ :=
      fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; clear * - this; omega))
    have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
      (Finset.subset_univ ({⟨i.val + 1, by clear * - i; omega⟩, ⟨j.val + 1, by clear * - j; omega⟩} : Finset (Fin M)))
    rw [Finset.sum_pair hne_f] at hle; exact hle
  have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
      (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
    intro L; induction L with | nil => intro _ h; simp at h | cons a r ih =>
      intro idx hidx val; cases idx with | zero => simp; omega | succ k =>
        have h := ih k (by simp at hidx; clear * - hidx; omega) val
        simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
  have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
  have hcost_oth : ∀ w : Fin (M - 1), w ≠ u →
      1 + ((bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).dF + (cf[w.val + 1]'(s5_lt_succ_len hcfl w.isLt)).dF) + (b₁ + c₁) ≤ (t - M) + q - 1 ∧
      2 * ((bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).dF + (cf[w.val + 1]'(s5_lt_succ_len hcfl w.isLt)).dF) ≤ s5ItemsDF bf + s5ItemsDF cf + 2 ∧
      1 + (Bu + (cf[w.val + 1]'(s5_lt_succ_len hcfl w.isLt)).dF) + b₁ ≤ (t - M) + q - 1 ∧
      2 * (Bu + (cf[w.val + 1]'(s5_lt_succ_len hcfl w.isLt)).dF) ≤ s5ItemsDF bf + s5ItemsDF cf + 2 ∧
      1 + ((bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).dF + Cu) + c₁ ≤ (t - M) + q - 1 ∧
      2 * ((bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).dF + Cu) ≤ s5ItemsDF bf + s5ItemsDF cf + 2 := fun w hwu => by
    have hbw := hsum_dF2 bf hbfl u w hwu.symm
    have hcw := hsum_dF2 cf hcfl u w hwu.symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (clear * - hbw hcw hB2u hC2u hBu_le hCu_le hBu_lb hCu_lb hbig hb1 hc1 hsum_bc hsum_f h3pq hp2 hpq hq3 hqt hMt1 hM4; omega)
  have hW0_pos : 1 ≤ eb0 + ec0 := by
    by_contra h0
    have hz : ebi.sum + eci.sum = 0 := by
      have h1 : ebi.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have := hdom_d00 hd00_pos i (by clear * - hi hebl; omega); clear * - this h0; omega)
      have h2 : eci.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        have := hdom_d00 hd00_pos i (by clear * - hi hecl; omega); clear * - this h0; omega)
      clear * - h1 h2; omega
    clear * - hz hebt hect h0 hb1 hc1; omega
  have hptu := hpt u.val u.isLt
  have hdi_u0 : di[u.val]'(hdil.symm ▸ u.isLt) = 0 := by clear * - hptu hbu2; omega
  have heb_u0 : ebi[u.val]'(hebl.symm ▸ u.isLt) = 0 := by clear * - hptu hbu2; omega
  have hec_u0 : eci[u.val]'(hecl.symm ▸ u.isLt) = 0 := by clear * - hptu hcu2; omega
  by_cases hother2 : ∃ v : Fin (M - 1), v ≠ u ∧
      ((cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).deg = 2 ∨ (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).deg = 2)
  · rcases hother2 with ⟨v, hvu, hcv2 | hbv2⟩
    · have hne_val : v.val ≠ u.val := fun h => hvu (Fin.ext h)
      let c_sw := cf.swap (u.val + 1) (v.val + 1)
      have hcsw_l : c_sw.length = M := by simp [c_sw, hcfl]
      have hcsw_ms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item) := Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
      have hcsw_0 : c_sw[0]'(by clear * - hM4 hcsw_l; omega) = cf[0]'(s5_lt0_len4 hcfl hM4) :=
        List.getElem_swap_of_ne (by omega) (by omega) _
      have hcsw_u : c_sw[u.val + 1]'(by clear * - u hcsw_l; omega) = cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt) := by rw [List.getElem_swap_left]; rw [dif_pos (by omega)]
      have hcsw_v : c_sw[v.val + 1]'(by clear * - v hcsw_l; omega) = cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt) := by rw [List.getElem_swap_right]; rw [dif_pos (by omega)]
      have hcsw_o : ∀ i (hi : i < M), i ≠ u.val + 1 → i ≠ v.val + 1 →
          c_sw[i]'(by clear * - hi hcsw_l; omega) = cf[i]'(by clear * - hi hcfl; omega) := fun i hi h1 h2 =>
        List.getElem_swap_of_ne h1 h2 _
      have hms_df : s5ItemsDF c_sw = s5ItemsDF cf := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcsw_ms
      have hms_ds : s5ItemsDS c_sw = s5ItemsDS cf := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcsw_ms
      have hms_cm : s5ItemsCMs c_sw = s5ItemsCMs cf := by simpa [s5ItemsCMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbc)) hcsw_ms
      have hms_be : s5ItemsBExt c_sw = s5ItemsBExt cf := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcsw_ms
      have hms_ce : s5ItemsCExt c_sw = s5ItemsCExt cf := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcsw_ms
      rw [← hcsw_ms]
      exact s5_originA1_Dm2_core hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 bf c_sw hbfl hcsw_l
        hbf_all (fun it hit => hcf_all it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit)))
        h2_b (fun it hit => h2_c it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit)))
        js je di ebi eci hdil hebl hecl hdt hb0e (by rw [hcsw_0]; exact hc0e)
        (fun i hi => by
          have h := hpt i hi; refine ⟨h.1, ?_⟩
          by_cases hiu : i = u.val
          · subst hiu; rw [hcsw_u]; clear * - h hcu2 hcv2; omega
          · by_cases hiv : i = v.val
            · subst hiv; rw [hcsw_v]; clear * - h hcu2 hcv2; omega
            · rw [hcsw_o (i + 1) (by clear * - hi; omega) (by clear * - hiu; omega) (by clear * - hiv; omega)]; exact h.2)
        hebt hect hne (by rw [hms_df]; exact hsum_f)
        (fun w => by
          by_cases hwu : w = u
          · subst w; rw [hcsw_u]; have hc := (hcost_oth v hvu).2.2.1; clear * - hc heb_u0 hec_u0 hb1; omega
          · by_cases hwv : w = v
            · subst w; rw [hcsw_v]; have hc := (hcost_oth v hvu).2.2.2.2.1
              have hptv := hpt v.val v.isLt; have hecv0 : eci[v.val]'(hecl.symm ▸ v.isLt) = 0 := by clear * - hptv hcv2; omega
              have hebv := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := v.val) (by clear * - v hebl; omega))
              clear * - hc hecv0 hebv hebt; omega
            · rw [hcsw_o (w.val + 1) (by clear * - w; omega) (fun h => hwu (Fin.ext (by clear * - h; omega))) (fun h => hwv (Fin.ext (by clear * - h; omega)))]
              have hc := (hcost_oth w hwu).1
              have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := w.val) (by clear * - w hebl; omega))
              have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := w.val) (by clear * - w hecl; omega))
              clear * - hc h1 h2 hebt hect; omega)
        (Or.inl (by clear * - hW0_pos; omega))
        (Or.inr (Or.inr ⟨fun w _ => by
          rw [hms_df]
          by_cases hwu : w = u
          · subst w; rw [hcsw_u]; have h := (hcost_oth v hvu).2.2.2.1; clear * - h hb1 hc1; omega
          · by_cases hwv : w = v
            · subst w; rw [hcsw_v]; have h := (hcost_oth v hvu).2.2.2.2.2; clear * - h hb1 hc1; omega
            · rw [hcsw_o (w.val + 1) (by clear * - w; omega) (fun h => hwu (Fin.ext (by clear * - h; omega))) (fun h => hwv (Fin.ext (by clear * - h; omega)))]
              have h := (hcost_oth w hwu).2.1; clear * - h hb1 hc1; omega, Or.inl (by clear * - hW0_pos; omega)⟩))
        (by rw [hms_ds]; exact hd)
    · have hne_val : v.val ≠ u.val := fun h => hvu (Fin.ext h)
      let b_sw := bf.swap (u.val + 1) (v.val + 1)
      have hbsw_l : b_sw.length = M := by simp [b_sw, hbfl]
      have hbsw_ms : (b_sw : Multiset S5Item) = (bf : Multiset S5Item) := Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
      have hbsw_0 : b_sw[0]'(by clear * - hM4 hbsw_l; omega) = bf[0]'(s5_lt0_len4 hbfl hM4) :=
        List.getElem_swap_of_ne (by omega) (by omega) _
      have hbsw_u : b_sw[u.val + 1]'(by clear * - u hbsw_l; omega) = bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt) := by rw [List.getElem_swap_left]; rw [dif_pos (by omega)]
      have hbsw_v : b_sw[v.val + 1]'(by clear * - v hbsw_l; omega) = bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt) := by rw [List.getElem_swap_right]; rw [dif_pos (by omega)]
      have hbsw_o : ∀ i (hi : i < M), i ≠ u.val + 1 → i ≠ v.val + 1 →
          b_sw[i]'(by clear * - hi hbsw_l; omega) = bf[i]'(by clear * - hi hbfl; omega) := fun i hi h1 h2 =>
        List.getElem_swap_of_ne h1 h2 _
      have hms_df : s5ItemsDF b_sw = s5ItemsDF bf := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbsw_ms
      have hms_ds : s5ItemsDS b_sw = s5ItemsDS bf := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbsw_ms
      have hms_wm : s5ItemsWMs b_sw = s5ItemsWMs bf := by simpa [s5ItemsWMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbsw_ms
      have hms_be : s5ItemsBExt b_sw = s5ItemsBExt bf := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbsw_ms
      have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt bf := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbsw_ms
      rw [← hbsw_ms]
      exact s5_originA1_Dm2_core hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_sw cf hbsw_l hcfl
        (fun it hit => hbf_all it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) hcf_all
        (fun it hit => h2_b it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) h2_c
        js je di ebi eci hdil hebl hecl hdt (by rw [hbsw_0]; exact hb0e) hc0e
        (fun i hi => by
          have h := hpt i hi; refine ⟨?_, h.2⟩
          by_cases hiu : i = u.val
          · subst hiu; rw [hbsw_u]; clear * - h hbu2 hbv2; omega
          · by_cases hiv : i = v.val
            · subst hiv; rw [hbsw_v]; clear * - h hbu2 hbv2; omega
            · rw [hbsw_o (i + 1) (by clear * - hi; omega) (by clear * - hiu; omega) (by clear * - hiv; omega)]; exact h.1)
        hebt hect hne (by rw [hms_df]; exact hsum_f)
        (fun w => by
          by_cases hwu : w = u
          · subst w; rw [hbsw_u]; have hc := (hcost_oth v hvu).2.2.2.2.1; clear * - hc heb_u0 hec_u0 hc1; omega
          · by_cases hwv : w = v
            · subst w; rw [hbsw_v]; have hc := (hcost_oth v hvu).2.2.1
              have hptv := hpt v.val v.isLt; have hebv0 : ebi[v.val]'(hebl.symm ▸ v.isLt) = 0 := by clear * - hptv hbv2; omega
              have hecv := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := v.val) (by clear * - v hecl; omega))
              clear * - hc hebv0 hecv hect; omega
            · rw [hbsw_o (w.val + 1) (by clear * - w; omega) (fun h => hwu (Fin.ext (by clear * - h; omega))) (fun h => hwv (Fin.ext (by clear * - h; omega)))]
              have hc := (hcost_oth w hwu).1
              have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := w.val) (by clear * - w hebl; omega))
              have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := w.val) (by clear * - w hecl; omega))
              clear * - hc h1 h2 hebt hect; omega)
        (Or.inl (by clear * - hW0_pos; omega))
        (Or.inr (Or.inr ⟨fun w _ => by
          rw [hms_df]
          by_cases hwu : w = u
          · subst w; rw [hbsw_u]; have h := (hcost_oth v hvu).2.2.2.2.2; clear * - h hb1 hc1; omega
          · by_cases hwv : w = v
            · subst w; rw [hbsw_v]; have h := (hcost_oth v hvu).2.2.2.1; clear * - h hb1 hc1; omega
            · rw [hbsw_o (w.val + 1) (by clear * - w; omega) (fun h => hwu (Fin.ext (by clear * - h; omega))) (fun h => hwv (Fin.ext (by clear * - h; omega)))]
              have h := (hcost_oth w hwu).2.1; clear * - h hb1 hc1; omega, Or.inl (by clear * - hW0_pos; omega)⟩))
        (by rw [hms_ds]; exact hd)
  · push Not at hother2
    have hoth3 : ∀ v : Fin (M - 1), v ≠ u →
        3 ≤ (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).deg ∧ 3 ≤ (cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).deg := fun v hv => by
      have h1 := (hbf_all _ (List.getElem_mem (n := v.val + 1) (by clear * - v hbfl; omega))).1
      have h2 := (hcf_all _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcfl; omega))).1
      have hne2 := hother2 v hv; clear * - h1 h2 hne2; omega
    rcases h4 with hb4 | hc4
    · exact s5_F3A_dm2_deg2_both_swap_b4 hM4 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 bf cf hbfl hcfl
        hbf_all hcf_all h2_b h2_c hb_dom js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt
        hebt hect hdom_d00 hsum_f hd00_pos u hbu2 hcu2 hsum_bc hW0_pos
        (fun w hwu => ⟨(hcost_oth w hwu).1, (hcost_oth w hwu).2.2.1, (hcost_oth w hwu).2.2.2.2.1⟩)
        hoth3 hb4 hd
    · exact s5_F3A_dm2_deg2_both_swap_c4 hM4 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 bf cf hbfl hcfl
        hbf_all hcf_all h2_b h2_c hc_dom js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt
        hebt hect hdom_d00 hsum_f hd00_pos u hbu2 hcu2 hsum_bc hW0_pos
        (fun w hwu => ⟨(hcost_oth w hwu).1, (hcost_oth w hwu).2.2.1, (hcost_oth w hwu).2.2.2.2.1⟩)
        hoth3 hc4 hd


private lemma s5_F3A_dm2_run_b {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hsum1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrb : sr + 3 ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (bf[i]'(hbfl.symm ▸ hi)).deg = 2 →
      2 * (bf[i]'(hbfl.symm ▸ hi)).dF ≤ s5ItemsDF bf + 2)
    (h2D_c2 : ∀ i (hi : i < M), (cf[i]'(hcfl.symm ▸ hi)).deg = 2 →
      2 * (cf[i]'(hcfl.symm ▸ hi)).dF ≤ s5ItemsDF cf + 2)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr_b : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (cf[1]'(s5g_lt1 hcfl hM3)).deg ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg ∧
        (cf[2]'(s5g_lt2_ge3 hcfl hM3)).deg ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg))
    (u : Fin (M - 1))
    (hu_fail : ∃ wu : ℕ,
      (1 + ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) + wu > (t - M) + q - 1 ∧
        2 * wu ≤ b₁ + c₁ + 2) ∨
      2 * ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) >
        s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁))
    (hu_big : 2 * ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) >
      s5ItemsDF bf + s5ItemsDF cf)
    (hbu3 : 3 ≤ (bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).deg)
    (hneed : ∀ d00' ds' de' eb0' ec0' (ebi' eci' : List ℕ)
      (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1), d00' + ds' + de' ≤ sr →
      3 + d00' + de' + ec0' = (cf[0]'(s5_lt0 hcfl hM3)).deg →
      2 + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).deg →
      eb0' + ebi'.sum = c₁ → ec0' + eci'.sum = b₁ →
      (0 < d00' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
      3 + d00' + ds' + eb0' = (bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).deg →
      2 + ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg →
      (M = 3 → 0 < d00' + ds' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
      1 + ((bf[0]'(s5_lt0 hbfl hM3)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) +
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_u : 2 * ((bf[0]'(s5_lt0 hbfl hM3)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) ≤
      s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁))
    (h2D_u_sh : 2 + ((bf[0]'(s5_lt0 hbfl hM3)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((bf[0]'(s5_lt0 hbfl hM3)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) ≤ (t - M) + q - 1))
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
  have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by clear * - hi; omega)
  have hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hi; omega)
  have hsum_dF : ∀ (L : List S5Item) (hL : L.length = M) (i : Fin (M - 1)),
      (L[0]'(s5_lt0_len hL hM3)).dF + (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF ≤ s5ItemsDF L := fun L hL i => by
    cases L with | nil => simp at hL; omega | cons a tl =>
      simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := i.val) (by simp at hL; clear * - hL i; omega))); omega
  have hsum_dF2 : ∀ (L : List S5Item) (hL : L.length = M) (i j : Fin (M - 1)), i ≠ j →
      (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF + (L[j.val + 1]'(s5_lt_succ_len hL j.isLt)).dF ≤ s5ItemsDF L := fun L hL i j hij => by
    have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro k hk _; simp
    dsimp only [s5ItemsDF]; rw [h1]
    have hne_f : (⟨i.val + 1, by clear * - i; omega⟩ : Fin M) ≠ ⟨j.val + 1, by clear * - j; omega⟩ :=
      fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; clear * - this; omega))
    have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
      (Finset.subset_univ ({⟨i.val + 1, by clear * - i; omega⟩, ⟨j.val + 1, by clear * - j; omega⟩} : Finset (Fin M)))
    rw [Finset.sum_pair hne_f] at hle; exact hle
  have hB_le : (bf[0]'(s5_lt0_len hbfl hM3)).dF + (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ s5ItemsDF bf := hsum_dF bf hbfl u
  have hR_lb : M + 2 * s5ItemsDF bf + 2 * s5ItemsDF cf + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1 := by
    clear * - hM3 hpq hq3 hqt hMt1 hsum_f; omega
  rcases hu_fail with ⟨wu, hwu_fail⟩
  rcases s5_hub_swap_b_resat_W0 bf cf hM3 hb1 hbfl hcfl hb2 hbf0 hc2 hcf0 hsum1 hsum2 hsr_b u hbu3
      (hb_dom _ (List.getElem_mem _)) with
    ⟨d00', ds', de', js', je', di', ebi', eci', eb0', ec0', hdil', hebl', hecl',
     hbswl, hbswms, hbsw0, hbswk, hbswo, hdt', hb0e', hc0e', hpt', hebt', hect', hne', hd00_W0', hxor_u', hM3_xor'⟩
  let b_sw := (bf.set 0 (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt))).set (u.val + 1) (bf[0]'(s5_lt0_len hbfl hM3))
  change b_sw.length = M at hbswl
  change (b_sw : Multiset S5Item) = (bf : Multiset S5Item) at hbswms
  have hms_w : s5ItemsWMs b_sw = s5ItemsWMs bf := by simpa [s5ItemsWMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbswms
  have hms_be : s5ItemsBExt b_sw = s5ItemsBExt bf := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbswms
  have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt bf := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbswms
  have hms_df : s5ItemsDF b_sw = s5ItemsDF bf := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbswms
  have hms_ds : s5ItemsDS b_sw = s5ItemsDS bf := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbswms
  have hbsw_sub : ∀ it ∈ b_sw, it ∈ bf := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
  have hcb_sw : ∀ v : Fin (M - 1),
      1 + ((b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF + (cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).dF) +
        (ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt)) ≤ (t - M) + q - 1 := fun v => by
    by_cases hvu : v = u
    · subst v; rw [hbswk]; have hptu := hpt' u.val u.isLt; rw [hbswk] at hptu
      exact hneed d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' (by clear * - hdt'; omega) hc0e' (by clear * - hptu; omega) hebt' hect' hxor_u'
        (by rw [← hbsw0]; exact hb0e') (by clear * - hptu; omega) (fun h3 hdp => hM3_xor' h3 hdp u.val u.isLt)
    · rw [hbswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
      have hbv := hsum_dF2 bf hbfl u v (Ne.symm hvu); have hcv := hsum_dF2 cf hcfl u v (Ne.symm hvu)
      have hebv := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := v.val) (by clear * - v hebl'; omega))
      have hecv := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := v.val) (by clear * - v hecl'; omega))
      exact s5_dm2_swap_v_ne hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 (by clear * - hsum_f; omega) hwu_fail (by clear * - hbv hcv; omega) (by clear * - hebv hecv hebt' hect'; omega) (fun hM3_eq => by
        by_cases hdp : 0 < d00' + ds' + de'
        · rcases hM3_xor' hM3_eq hdp v.val v.isLt with hz | hz
          · left; clear * - hz hecv hect' hc1; omega
          · left; clear * - hz hebv hebt' hb1; omega
        · by_cases hE2 : b₁ = 1 ∧ c₁ = 1; · exact Or.inr hE2
          left; by_contra hge
          have hptv := hpt' v.val v.isLt; have hptu := hpt' u.val u.isLt
          have hc_le := hc_dom _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcfl; omega))
          have hb_le : (b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).deg ≤ (b_sw[u.val + 1]'(s5_lt_succ_len hbswl u.isLt)).deg := by
            rw [hbswk, hbswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
            exact hb_dom _ (List.getElem_mem _)
          have hebu0 : ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 := by
            have h2s : ebi'[v.val]'(hebl'.symm ▸ v.isLt) + ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ ebi'.sum := by
              have hof : ebi' = List.ofFn (fun k : Fin (M - 1) => ebi'[k.val]'(hebl'.symm ▸ k.isLt)) := by
                apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
              have hsum_of : ebi'.sum = (List.ofFn (fun k : Fin (M - 1) => ebi'[k.val]'(hebl'.symm ▸ k.isLt))).sum := congrArg List.sum hof
              rw [hsum_of, List.sum_ofFn]
              have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => ebi'[k.val]'(hebl'.symm ▸ k.isLt))
                (Finset.subset_univ ({v, u} : Finset (Fin (M - 1))))
              rw [Finset.sum_pair hvu] at hle; exact hle
            clear * - h2s hge hebv hecv hebt' hect'; omega
          have hdi_u : di'[u.val]'(hdil'.symm ▸ u.isLt) ≤ sr := by
            have := List.le_sum_of_mem (List.getElem_mem (l := di') (n := u.val) (by clear * - u hdil'; omega)); clear * - this hdt'; omega
          have hds0 : ds' = 0 := by clear * - hdp; omega
          have hde0 : de' = 0 := by clear * - hdp; omega
          dsimp only [b_sw] at hb_le
          simp only [hds0, hde0, ite_self] at hptv hptu
          clear * - hge hebv hecv hebt' hect' hdp hptv hptu hc0e' hc_le hb_le hebu0 hdi_u hM3_eq hsrb hb1 hc1 hE2; omega)
  have h2D_sw : ∀ v : Fin (M - 1),
      2 * ((b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF + (cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).dF) ≤
        s5ItemsDF b_sw + s5ItemsDF cf + (b₁ + c₁) := fun v => by
    rw [hms_df]
    by_cases hvu : v = u
    · subst v; rw [hbswk]; exact h2D_u
    · rw [hbswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
      have hbv := hsum_dF2 bf hbfl u v (Ne.symm hvu); have hcv := hsum_dF2 cf hcfl u v (Ne.symm hvu)
      clear * - hbv hcv hu_big; omega
  have hadd_sw : eb0' + ec0' = 0 → (∃ u0 : Fin (M - 1), ∀ w : Fin (M - 1), w ≠ u0 → ebi'[w.val]'(hebl'.symm ▸ w.isLt) + eci'[w.val]'(hecl'.symm ▸ w.isLt) = 0) →
      ∀ v : Fin (M - 1), ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt) = 0 →
      (3 ≤ (b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).deg ∨ 3 ≤ (cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).deg) →
      2 + ((b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF + (cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF + (cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).dF) ≤ (t - M) + q - 1) := by
    intro _ _ v _ _
    by_cases hvu : v = u
    · subst v; rw [hbswk]; exact h2D_u_sh
    · rw [hbswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
      have hbv := hsum_dF2 bf hbfl u v (Ne.symm hvu); have hcv := hsum_dF2 cf hcfl u v (Ne.symm hvu)
      exact ⟨by clear * - hbv hcv hu_big hR_lb hM3 hb1 hc1; omega,
        fun hE3 => by clear * - hbv hcv hu_big hE3 hR_lb hM3 hb1 hc1; omega⟩
  have h2D_bsw2 : ∀ i (hi : i < M), (b_sw[i]'(by clear * - hi hbswl; omega)).deg = 2 →
      2 * (b_sw[i]'(by clear * - hi hbswl; omega)).dF ≤ s5ItemsDF b_sw + 2 := fun i hi hb2i => by
    rw [hms_df]
    have hmem : b_sw[i]'(by clear * - hi hbswl; omega) ∈ bf := hbsw_sub _ (List.getElem_mem _)
    rcases List.getElem_of_mem hmem with ⟨k, hk, hk_eq⟩
    rw [← hk_eq] at hb2i ⊢; exact h2D_b2 k (by clear * - hk hbfl; omega) hb2i
  have hna3_sw : ¬ ((∀ it ∈ b_sw, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨hb3, hc3, hsr3, hb1', hc1'⟩
    exact hna3 ⟨fun it hit => hb3 it (Multiset.mem_coe.mp (hbswms.symm ▸ Multiset.mem_coe.mpr hit)), hc3, hsr3, hb1', hc1'⟩
  rw [← hbswms]
  exact s5_F3A_dm2_from_alloc_sym (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 b_sw cf hbswl hcfl
      (fun it hit => hbf_all it (hbsw_sub it hit)) hcf_all (fun it hit => h2_b it (hbsw_sub it hit)) h2_c
      (Or.inr hc_dom) js' je' di' ebi' eci' hdil' hebl' hecl' hdt' hb0e' hc0e' hpt'
      hebt' hect' hne' (by rw [hms_df]; exact hsum_f) hcb_sw (fun v _ => h2D_sw v) hadd_sw
      (fun u0 v hv_ne _ _ _ hcv2 hbu0 hb_le3 => by
        by_cases hu0u : u0 = u
        · subst u0; rw [hbswk]
          have hcv := hsum_dF2 cf hcfl u v (Ne.symm hv_ne)
          exact s5_dm2_swap_v_ne hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 (by clear * - hsum_f; omega) hwu_fail
            (by clear * - hB_le hcv; omega) (by clear * - hb1; omega) (fun _ => Or.inl (by clear * - hb1; omega))
        · have hu0_ne_k : u0.val + 1 ≠ u.val + 1 := fun h => hu0u (Fin.ext (Nat.succ.inj h))
          rw [hbswo (u0.val + 1) (by clear * - u0; omega) (by omega) hu0_ne_k] at hbu0 ⊢
          have hb0_le3 : (bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ 3 := by
            have h := hb_le3 u (Ne.symm hu0u); rw [hbswk] at h; exact h
          have hlex := List.pairwise_iff_getElem.mp hbflex 0 (u0.val + 1) (by clear * - hM3 hbfl; omega) (by clear * - u0 hbfl; omega) (by omega)
          dsimp only [s5LexItems] at hlex
          have hc1_eq : c₁ = 1 := by clear * - hlex hb0_le3 hbu0 hc1; omega
          have hbu_le_b0 : (bf[u0.val + 1]'(s5_lt_succ_len hbfl u0.isLt)).dF ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF := by
            clear * - hlex hb0_le3 hbu0 hc1_eq; omega
          have hb0_sum := hsum_dF bf hbfl u0
          have h2c := h2D_c2 (v.val + 1) (by clear * - v; omega) hcv2
          have hcv_le : (cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).dF ≤ s5ItemsDF cf :=
            List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
          clear * - hbu_le_b0 hb0_sum h2c hcv_le hc1_eq hR_lb hM3 hb1; omega)
      (fun u0 v _ _ hc0_3 hbv2 _ hcu0 _ => by
        have hlex := List.pairwise_iff_getElem.mp hcflex 0 (u0.val + 1) (by clear * - hM3 hcfl; omega) (by clear * - u0 hcfl; omega) (by omega)
        dsimp only [s5LexItems] at hlex
        have hb1_eq : b₁ = 1 := by clear * - hlex hc0_3 hcu0 hb1; omega
        have hcu_le_c0 : (cf[u0.val + 1]'(s5_lt_succ_len hcfl u0.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF := by
          clear * - hlex hc0_3 hcu0 hb1_eq; omega
        have hc0_sum := hsum_dF cf hcfl u0
        have h2b := h2D_bsw2 (v.val + 1) (by clear * - v; omega) hbv2
        have hbv_le : (b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF ≤ s5ItemsDF b_sw :=
          List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
        rw [hms_df] at h2b hbv_le
        clear * - hcu_le_c0 hc0_sum h2b hbv_le hb1_eq hR_lb hM3 hc1; omega)
      hd00_W0' hna3_sw (hd.trans (by rw [hms_ds]))


private lemma s5_F3A_dm2_run_c {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hsum1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁)
    (h2D_b2 : ∀ i (hi : i < M), (bf[i]'(hbfl.symm ▸ hi)).deg = 2 →
      2 * (bf[i]'(hbfl.symm ▸ hi)).dF ≤ s5ItemsDF bf + 2)
    (h2D_c2 : ∀ i (hi : i < M), (cf[i]'(hcfl.symm ▸ hi)).deg = 2 →
      2 * (cf[i]'(hcfl.symm ▸ hi)).dF ≤ s5ItemsDF cf + 2)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr_c : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (bf[1]'(s5g_lt1 hbfl hM3)).deg ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg ∧
        (bf[2]'(s5g_lt2_ge3 hbfl hM3)).deg ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg))
    (u : Fin (M - 1))
    (hu_fail : ∃ wu : ℕ,
      (1 + ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) + wu > (t - M) + q - 1 ∧
        2 * wu ≤ b₁ + c₁ + 2) ∨
      2 * ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) >
        s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁))
    (hu_big : 2 * ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF) >
      s5ItemsDF bf + s5ItemsDF cf)
    (hcu3 : 3 ≤ (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).deg)
    (hneed : ∀ d00'' ds'' de'' eb0'' ec0'' (ebi'' eci'' : List ℕ)
      (hebl'' : ebi''.length = M - 1) (hecl'' : eci''.length = M - 1), d00'' + ds'' + de'' ≤ sr →
      3 + d00'' + ds'' + eb0'' = (bf[0]'(s5_lt0 hbfl hM3)).deg →
      2 + ebi''[u.val]'(hebl''.symm ▸ u.isLt) ≤ (bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).deg →
      eb0'' + ebi''.sum = c₁ → ec0'' + eci''.sum = b₁ →
      (0 < d00'' + ds'' → ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 ∨ eci''[u.val]'(hecl''.symm ▸ u.isLt) = 0) →
      3 + d00'' + de'' + ec0'' = (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).deg →
      2 + eci''[u.val]'(hecl''.symm ▸ u.isLt) ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg →
      (M = 3 → 0 < d00'' + ds'' + de'' → ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 ∨ eci''[u.val]'(hecl''.symm ▸ u.isLt) = 0) →
      1 + ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[0]'(s5_lt0 hcfl hM3)).dF) +
        (ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (h2D_u : 2 * ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[0]'(s5_lt0 hcfl hM3)).dF) ≤
      s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁))
    (h2D_u_sh : 2 + ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[0]'(s5_lt0 hcfl hM3)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((bf[u.val + 1]'(s5_succ_lt hbfl u.isLt)).dF + (cf[0]'(s5_lt0 hcfl hM3)).dF) ≤ (t - M) + q - 1))
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
  have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by clear * - hi; omega)
  have hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hi; omega)
  have hsum_dF : ∀ (L : List S5Item) (hL : L.length = M) (i : Fin (M - 1)),
      (L[0]'(s5_lt0_len hL hM3)).dF + (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF ≤ s5ItemsDF L := fun L hL i => by
    cases L with | nil => simp at hL; omega | cons a tl =>
      simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := i.val) (by simp at hL; clear * - hL i; omega))); omega
  have hsum_dF2 : ∀ (L : List S5Item) (hL : L.length = M) (i j : Fin (M - 1)), i ≠ j →
      (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF + (L[j.val + 1]'(s5_lt_succ_len hL j.isLt)).dF ≤ s5ItemsDF L := fun L hL i j hij => by
    have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro k hk _; simp
    dsimp only [s5ItemsDF]; rw [h1]
    have hne_f : (⟨i.val + 1, by clear * - i; omega⟩ : Fin M) ≠ ⟨j.val + 1, by clear * - j; omega⟩ :=
      fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; clear * - this; omega))
    have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
      (Finset.subset_univ ({⟨i.val + 1, by clear * - i; omega⟩, ⟨j.val + 1, by clear * - j; omega⟩} : Finset (Fin M)))
    rw [Finset.sum_pair hne_f] at hle; exact hle
  have hC_le : (cf[0]'(s5_lt0_len hcfl hM3)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ s5ItemsDF cf := hsum_dF cf hcfl u
  have hR_lb : M + 2 * s5ItemsDF bf + 2 * s5ItemsDF cf + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1 := by
    clear * - hM3 hpq hq3 hqt hMt1 hsum_f; omega
  rcases hu_fail with ⟨wu, hwu_fail⟩
  rcases s5_hub_swap_c_resat_W0 bf cf hM3 hc1 hbfl hcfl hb2 hbf0 hc2 hcf0 hsum1 hsum2 hsr_c u hcu3
      (hc_dom _ (List.getElem_mem _)) with
    ⟨d00'', ds'', de'', js'', je'', di'', ebi'', eci'', eb0'', ec0'', hdil'', hebl'', hecl'',
     hcswl, hcswms, hcsw0, hcswk, hcswo, hdt'', hb0e'', hc0e'', hpt'', hebt'', hect'', hne'', hd00_W0'', hxor_u'', hM3_xor''⟩
  let c_sw := (cf.set 0 (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt))).set (u.val + 1) (cf[0]'(s5_lt0_len hcfl hM3))
  change c_sw.length = M at hcswl
  change (c_sw : Multiset S5Item) = (cf : Multiset S5Item) at hcswms
  have hms_c : s5ItemsCMs c_sw = s5ItemsCMs cf := by simpa [s5ItemsCMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbc)) hcswms
  have hms_be : s5ItemsBExt c_sw = s5ItemsBExt cf := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcswms
  have hms_ce : s5ItemsCExt c_sw = s5ItemsCExt cf := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcswms
  have hms_df : s5ItemsDF c_sw = s5ItemsDF cf := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcswms
  have hms_ds : s5ItemsDS c_sw = s5ItemsDS cf := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcswms
  have hcsw_sub : ∀ it ∈ c_sw, it ∈ cf := fun it hit => Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)
  have hcb_sw : ∀ v : Fin (M - 1),
      1 + ((bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF) +
        (ebi''[v.val]'(by clear * - v hebl''; omega) + eci''[v.val]'(by clear * - v hecl''; omega)) ≤ (t - M) + q - 1 := fun v => by
    by_cases hvu : v = u
    · subst v; rw [hcswk]; have hptu := hpt'' u.val u.isLt; rw [hcswk] at hptu
      exact hneed d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' (by clear * - hdt''; omega) hb0e'' (by clear * - hptu; omega) hebt'' hect'' hxor_u''
        (by rw [← hcsw0]; exact hc0e'') (by clear * - hptu; omega) (fun h3 hdp => hM3_xor'' h3 hdp u.val u.isLt)
    · rw [hcswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
      have hbv := hsum_dF2 bf hbfl u v (Ne.symm hvu); have hcv := hsum_dF2 cf hcfl u v (Ne.symm hvu)
      have hebv := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := v.val) (by clear * - v hebl''; omega))
      have hecv := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := v.val) (by clear * - v hecl''; omega))
      exact s5_dm2_swap_v_ne hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 (by clear * - hsum_f; omega) hwu_fail (by clear * - hbv hcv; omega) (by clear * - hebv hecv hebt'' hect''; omega) (fun hM3_eq => by
        by_cases hdp : 0 < d00'' + ds'' + de''
        · rcases hM3_xor'' hM3_eq hdp v.val v.isLt with hz | hz
          · left; clear * - hz hecv hect'' hc1; omega
          · left; clear * - hz hebv hebt'' hb1; omega
        · by_cases hE2 : b₁ = 1 ∧ c₁ = 1; · exact Or.inr hE2
          left; by_contra hge
          have hptv := hpt'' v.val v.isLt; have hptu := hpt'' u.val u.isLt
          have hb_le := hb_dom _ (List.getElem_mem (n := v.val + 1) (by clear * - v hbfl; omega))
          have hc_le : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg ≤ (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg := by
            rw [hcswk, hcswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
            exact hc_dom _ (List.getElem_mem _)
          have hecu0 : eci''[u.val]'(by clear * - u hecl''; omega) = 0 := by
            have h2s : eci''[v.val]'(by clear * - v hecl''; omega) + eci''[u.val]'(by clear * - u hecl''; omega) ≤ eci''.sum := by
              have hof : eci'' = List.ofFn (fun k : Fin (M - 1) => eci''[k.val]'(by clear * - k hecl''; omega)) := by
                apply List.ext_getElem (by simp [hecl'']); intro i hi _; simp
              have hsum_of : eci''.sum = (List.ofFn (fun k : Fin (M - 1) => eci''[k.val]'(by clear * - k hecl''; omega))).sum := congrArg List.sum hof
              rw [hsum_of, List.sum_ofFn]
              have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => eci''[k.val]'(by clear * - k hecl''; omega))
                (Finset.subset_univ ({v, u} : Finset (Fin (M - 1))))
              rw [Finset.sum_pair hvu] at hle; exact hle
            clear * - h2s hge hebv hecv hebt'' hect''; omega
          have hdi_u : di''[u.val]'(by clear * - u hdil''; omega) ≤ sr := by
            have := List.le_sum_of_mem (List.getElem_mem (l := di'') (n := u.val) (by clear * - u hdil''; omega)); clear * - this hdt''; omega
          have hds0 : ds'' = 0 := by clear * - hdp; omega
          have hde0 : de'' = 0 := by clear * - hdp; omega
          dsimp only [c_sw] at hc_le
          simp only [hds0, hde0, ite_self] at hptv hptu
          clear * - hge hebv hecv hebt'' hect'' hdp hptv hptu hb0e'' hb_le hc_le hecu0 hdi_u hM3_eq hsrc hb1 hc1 hE2; omega)
  have h2D_sw : ∀ v : Fin (M - 1),
      2 * ((bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF) ≤
        s5ItemsDF bf + s5ItemsDF c_sw + (b₁ + c₁) := fun v => by
    rw [hms_df]
    by_cases hvu : v = u
    · subst v; rw [hcswk]; exact h2D_u
    · rw [hcswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
      have hbv := hsum_dF2 bf hbfl u v (Ne.symm hvu); have hcv := hsum_dF2 cf hcfl u v (Ne.symm hvu)
      clear * - hbv hcv hu_big; omega
  have hadd_sw : eb0'' + ec0'' = 0 → (∃ u0 : Fin (M - 1), ∀ w : Fin (M - 1), w ≠ u0 → ebi''[w.val]'(by clear * - w hebl''; omega) + eci''[w.val]'(by clear * - w hecl''; omega) = 0) →
      ∀ v : Fin (M - 1), ebi''[v.val]'(by clear * - v hebl''; omega) + eci''[v.val]'(by clear * - v hecl''; omega) = 0 →
      (3 ≤ (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).deg ∨ 3 ≤ (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg) →
      2 + ((bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF) ≤ (t - M) + q - 1 ∧
      (3 ≤ b₁ + c₁ → 3 + ((bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF) ≤ (t - M) + q - 1) := by
    intro _ _ v _ _
    by_cases hvu : v = u
    · subst v; rw [hcswk]; exact h2D_u_sh
    · rw [hcswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
      have hbv := hsum_dF2 bf hbfl u v (Ne.symm hvu); have hcv := hsum_dF2 cf hcfl u v (Ne.symm hvu)
      exact ⟨by clear * - hbv hcv hu_big hR_lb hM3 hb1 hc1; omega,
        fun hE3 => by clear * - hbv hcv hu_big hE3 hR_lb hM3 hb1 hc1; omega⟩
  have h2D_csw2 : ∀ i (hi : i < M), (c_sw[i]'(by clear * - hi hcswl; omega)).deg = 2 →
      2 * (c_sw[i]'(by clear * - hi hcswl; omega)).dF ≤ s5ItemsDF c_sw + 2 := fun i hi hc2i => by
    rw [hms_df]
    have hmem : c_sw[i]'(by clear * - hi hcswl; omega) ∈ cf := hcsw_sub _ (List.getElem_mem _)
    rcases List.getElem_of_mem hmem with ⟨k, hk, hk_eq⟩
    rw [← hk_eq] at hc2i ⊢; exact h2D_c2 k (by clear * - hk hcfl; omega) hc2i
  have hna3_sw : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ c_sw, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨hb3, hc3, hsr3, hb1', hc1'⟩
    exact hna3 ⟨hb3, fun it hit => hc3 it (Multiset.mem_coe.mp (hcswms.symm ▸ Multiset.mem_coe.mpr hit)), hsr3, hb1', hc1'⟩
  rw [← hcswms]
  exact s5_F3A_dm2_from_alloc_sym (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 bf c_sw hbfl hcswl
      hbf_all (fun it hit => hcf_all it (hcsw_sub it hit)) h2_b (fun it hit => h2_c it (hcsw_sub it hit))
      (Or.inl hb_dom) js'' je'' di'' ebi'' eci'' hdil'' hebl'' hecl'' hdt'' hb0e'' hc0e'' hpt''
      hebt'' hect'' hne'' (by rw [hms_df]; exact hsum_f) hcb_sw (fun v _ => h2D_sw v) hadd_sw
      (fun u0 v _ hb0_3 _ _ hcv2 hbu0 _ => by
        have hlex := List.pairwise_iff_getElem.mp hbflex 0 (u0.val + 1) (by clear * - hM3 hbfl; omega) (by clear * - u0 hbfl; omega) (by omega)
        dsimp only [s5LexItems] at hlex
        have hc1_eq : c₁ = 1 := by clear * - hlex hb0_3 hbu0 hc1; omega
        have hbu_le_b0 : (bf[u0.val + 1]'(s5_lt_succ_len hbfl u0.isLt)).dF ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF := by
          clear * - hlex hb0_3 hbu0 hc1_eq; omega
        have hb0_sum := hsum_dF bf hbfl u0
        have h2c := h2D_csw2 (v.val + 1) (by clear * - v; omega) hcv2
        have hcv_le : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ s5ItemsDF c_sw :=
          List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
        rw [hms_df] at h2c hcv_le
        clear * - hbu_le_b0 hb0_sum h2c hcv_le hc1_eq hR_lb hM3 hb1; omega)
      (fun u0 v hv_ne _ _ hbv2 _ hcu0 hc_le3 => by
        by_cases hu0u : u0 = u
        · subst u0; rw [hcswk]
          have hbv := hsum_dF2 bf hbfl u v (Ne.symm hv_ne)
          exact s5_dm2_swap_v_ne hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 (by clear * - hsum_f; omega) hwu_fail
            (by clear * - hbv hC_le; omega) (by clear * - hc1; omega) (fun _ => Or.inl (by clear * - hc1; omega))
        · have hu0_ne_k : u0.val + 1 ≠ u.val + 1 := fun h => hu0u (Fin.ext (Nat.succ.inj h))
          rw [hcswo (u0.val + 1) (by clear * - u0; omega) (by omega) hu0_ne_k] at hcu0 ⊢
          have hc0_le3 : (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ 3 := by
            have h := hc_le3 u (Ne.symm hu0u); rw [hcswk] at h; exact h
          have hlex := List.pairwise_iff_getElem.mp hcflex 0 (u0.val + 1) (by clear * - hM3 hcfl; omega) (by clear * - u0 hcfl; omega) (by omega)
          dsimp only [s5LexItems] at hlex
          have hb1_eq : b₁ = 1 := by clear * - hlex hc0_le3 hcu0 hb1; omega
          have hcu_le_c0 : (cf[u0.val + 1]'(s5_lt_succ_len hcfl u0.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF := by
            clear * - hlex hc0_le3 hcu0 hb1_eq; omega
          have hc0_sum := hsum_dF cf hcfl u0
          have h2b := h2D_b2 (v.val + 1) (by clear * - v; omega) hbv2
          have hbv_le : (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF ≤ s5ItemsDF bf :=
            List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
          clear * - hcu_le_c0 hc0_sum h2b hbv_le hb1_eq hR_lb hM3 hc1; omega)
      hd00_W0'' hna3_sw (hd.trans (by rw [hms_ds]))


private lemma s5_F3A_terminal_Dm2_gen {d M p q t sr b₁ c₁ : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf_all : ∀ it ∈ cf, it.valid false) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (h2_b : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (h2_c : ∀ it ∈ cf, ∀ op ∈ it.ops, s5OpDF op ≤ 2)
    (hsum1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (bf[i]'(hbfl.symm ▸ hi)).deg = 2 →
      2 * (bf[i]'(hbfl.symm ▸ hi)).dF ≤ s5ItemsDF bf + 2)
    (h2D_c2 : ∀ i (hi : i < M), (cf[i]'(hcfl.symm ▸ hi)).deg = 2 →
      2 * (cf[i]'(hcfl.symm ▸ hi)).dF ≤ s5ItemsDF cf + 2)
    (hdeg2_u1z :
      (∀ it ∈ bf, it.deg = 2 → it.u1 = 0 → it.dF = 0) ∨
      (∀ it ∈ cf, it.deg = 2 → it.u1 = 0 → it.dF = 0) ∨
      (bf[0]'(s5_lt0 hbfl hM3)).deg ≤ 4 ∨
      (cf[0]'(s5_lt0 hcfl hM3)).deg ≤ 4)
    (hnot33_D0 : s5ItemsDF bf + s5ItemsDF cf = 0 →
      ¬ ((bf[0]'(s5_lt0 hbfl hM3)).deg = 3 ∧ (cf[0]'(s5_lt0 hcfl hM3)).deg = 3))
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dm2Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
  swap
  · exact s5_originA_hi_regime_close hM3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl hbflex hcflex
      hbf_all hbf0 hcf_all hcf0 hnot33_D0 hsum1 hsum2 hsum_f hsrc hsrb hsr hd
  rcases hlow with ⟨hMt1, hMpq⟩
  by_cases hD0 : s5ItemsDF bf + s5ItemsDF cf = 0
  · have hb_df0 : ∀ it ∈ bf, it.dF = 0 := fun it hit => by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit); dsimp only [s5ItemsDF] at hD0; clear * - this hD0; omega
    have hc_df0 : ∀ it ∈ cf, it.dF = 0 := fun it hit => by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hit); dsimp only [s5ItemsDF] at hD0; clear * - this hD0; omega
    exact s5_originA1_Dm2_finish hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 bf cf hbfl hcfl
      hbflex hcflex hbf_all hbf0 hcf_all hcf0 h2_b h2_c hsum1 hsum2 hsum_f hsrc hsrb
      (fun i hi _ => by rw [hb_df0 _ (List.getElem_mem _)]; omega)
      (fun it hit _ => hc_df0 it hit) hnot33_D0 (fun h => (hna3 h).elim) (Or.inl hsr) hd
  · have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
    have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
    have hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg := fun it hit => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      cases i with | zero => exact le_rfl | succ j =>
        exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by clear * - hi; omega)
    have hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := fun it hit => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      cases i with | zero => exact le_rfl | succ j =>
        exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hi; omega)
    have hsum_dF : ∀ (L : List S5Item) (hL : L.length = M) (i : Fin (M - 1)),
        (L[0]'(s5_lt0_len hL hM3)).dF + (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF ≤ s5ItemsDF L := by
      intro L hL i
      have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro k hk _; simp
      dsimp only [s5ItemsDF]; rw [h1]
      have hne_f : (⟨0, by clear * - hM3; omega⟩ : Fin M) ≠ ⟨i.val + 1, by clear * - i; omega⟩ :=
        fun h => by have := congrArg Fin.val h; simp at this
      have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
        (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, ⟨i.val + 1, by clear * - i; omega⟩} : Finset (Fin M)))
      rw [Finset.sum_pair hne_f] at hle; exact hle
    have hsum_dF2 : ∀ (L : List S5Item) (hL : L.length = M) (i j : Fin (M - 1)), i ≠ j →
        (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF + (L[j.val + 1]'(s5_lt_succ_len hL j.isLt)).dF ≤ s5ItemsDF L := by
      intro L hL i j hij
      have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro k hk _; simp
      dsimp only [s5ItemsDF]; rw [h1]
      have hne_f : (⟨i.val + 1, by clear * - i; omega⟩ : Fin M) ≠ ⟨j.val + 1, by clear * - j; omega⟩ :=
        fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; clear * - this; omega))
      have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
        (Finset.subset_univ ({⟨i.val + 1, by clear * - i; omega⟩, ⟨j.val + 1, by clear * - j; omega⟩} : Finset (Fin M)))
      rw [Finset.sum_pair hne_f] at hle; exact hle
    have hswap_b_lex : ∀ (c_in : List S5Item) (hcin : c_in.length = M)
        (h2D_cin : ∀ i (hi : i < M), (c_in[i]'(by clear * - hi hcin; omega)).deg = 2 → 2 * (c_in[i]'(by clear * - hi hcin; omega)).dF ≤ s5ItemsDF c_in + 2)
        (hdf_cin : s5ItemsDF c_in = s5ItemsDF cf),
        ∀ (u0 v : Fin (M - 1)), v ≠ u0 →
          (bf[0]'(s5_lt0_len hbfl hM3)).deg = 3 →
          (c_in[0]'(by clear * - hM3 hcin; omega)).deg = 3 →
          (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).deg = 2 →
          (c_in[v.val + 1]'(by clear * - v hcin; omega)).deg = 2 →
          (bf[u0.val + 1]'(s5_lt_succ_len hbfl u0.isLt)).deg = 2 + c₁ →
          (∀ w : Fin (M - 1), w ≠ u0 → (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).deg ≤ 3) →
          1 + ((bf[u0.val + 1]'(s5_lt_succ_len hbfl u0.isLt)).dF +
            (c_in[v.val + 1]'(by clear * - v hcin; omega)).dF) + c₁ ≤ (t - M) + q - 1 := by
      intro c_in hcin h2D_cin hdf_cin u0 v _ hb0_3 _ _ hcv2 hbu0 _
      have hlex := List.pairwise_iff_getElem.mp hbflex 0 (u0.val + 1) (by clear * - hM3 hbfl; omega) (by clear * - u0 hbfl; omega) (by omega)
      dsimp only [s5LexItems] at hlex
      have hc1_eq : c₁ = 1 := by clear * - hlex hb0_3 hbu0 hc1; omega
      have hbu_le_b0 : (bf[u0.val + 1]'(s5_lt_succ_len hbfl u0.isLt)).dF ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF := by
        clear * - hlex hb0_3 hbu0 hc1_eq; omega
      have hb0_sum := hsum_dF bf hbfl u0
      have h2c := h2D_cin (v.val + 1) (by clear * - v; omega) hcv2
      clear * - hbu_le_b0 hb0_sum h2c hdf_cin hc1_eq hsum_f hp2 hpq hq3 hqt hMt1 hM3 hb1; omega
    have hswap_c_lex : ∀ (b_in : List S5Item) (hbin : b_in.length = M)
        (h2D_bin : ∀ i (hi : i < M), (b_in[i]'(by clear * - hi hbin; omega)).deg = 2 → 2 * (b_in[i]'(by clear * - hi hbin; omega)).dF ≤ s5ItemsDF b_in + 2)
        (hdf_bin : s5ItemsDF b_in = s5ItemsDF bf),
        ∀ (u0 v : Fin (M - 1)), v ≠ u0 →
          (b_in[0]'(s5_lt0_len hbin hM3)).deg = 3 →
          (cf[0]'(s5_lt0_len hcfl hM3)).deg = 3 →
          (b_in[v.val + 1]'(s5_lt_succ_len hbin v.isLt)).deg = 2 →
          (cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).deg = 2 →
          (cf[u0.val + 1]'(s5_lt_succ_len hcfl u0.isLt)).deg = 2 + b₁ →
          (∀ w : Fin (M - 1), w ≠ u0 → (cf[w.val + 1]'(s5_lt_succ_len hcfl w.isLt)).deg ≤ 3) →
          1 + ((b_in[v.val + 1]'(s5_lt_succ_len hbin v.isLt)).dF +
            (cf[u0.val + 1]'(s5_lt_succ_len hcfl u0.isLt)).dF) + b₁ ≤ (t - M) + q - 1 := by
      intro b_in hbin h2D_bin hdf_bin u0 v _ _ hc0_3 hbv2 _ hcu0 _
      have hlex := List.pairwise_iff_getElem.mp hcflex 0 (u0.val + 1) (by clear * - hM3 hcfl; omega) (by clear * - u0 hcfl; omega) (by omega)
      dsimp only [s5LexItems] at hlex
      have hb1_eq : b₁ = 1 := by clear * - hlex hc0_3 hcu0 hb1; omega
      have hcu_le_c0 : (cf[u0.val + 1]'(s5_lt_succ_len hcfl u0.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF := by
        clear * - hlex hc0_3 hcu0 hb1_eq; omega
      have hc0_sum := hsum_dF cf hcfl u0
      have h2b := h2D_bin (v.val + 1) (by clear * - v; omega) hbv2
      clear * - hcu_le_c0 hc0_sum h2b hdf_bin hb1_eq hsum_f hp2 hpq hq3 hqt hMt1 hM3 hc1; omega
    rcases s5_diag_originA1_dom bf cf hM3 hbfl hcfl hbpw hb2 hbf0 hcpw hc2 hcf0 hsum1 hsum2
        (by rcases hsr with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h, by clear * - h hsrb; omega, by clear * - h hsrc; omega⟩)) with
      ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
       hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, hdom_d00, hW_le2, _⟩
    have hd00_W0 : d00 = 0 ∨ M = 3 ∨ 1 ≤ eb0 + ec0 := by
      by_cases h0 : d00 = 0; · exact Or.inl h0
      right; right; by_contra hW0z
      have hsum_e : ebi.sum + eci.sum = 0 := by
        have h1 : ebi.sum = 0 := List.sum_eq_zero (fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          have := hdom_d00 (by clear * - h0; omega) i (by clear * - hi hebl; omega); clear * - this hW0z; omega)
        have h2 : eci.sum = 0 := List.sum_eq_zero (fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
          have := hdom_d00 (by clear * - h0; omega) i (by clear * - hi hecl; omega); clear * - this hW0z; omega)
        clear * - h1 h2; omega
      clear * - hsum_e hebt hect hW0z hb1 hc1; omega
    by_cases hid_ok : (∀ u : Fin (M - 1),
        1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) +
          (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1) ∧
        (∀ u : Fin (M - 1),
          (3 ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg ∨
            3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg ∨
            (0 < d00 ∧ 4 ≤ M ∧
              (((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).ops ++ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length = 0)) →
          2 * ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) ≤
            s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁))
    · exact s5_F3A_dm2_from_alloc_sym hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 bf cf hbfl hcfl
        hbf_all hcf_all h2_b h2_c (Or.inl hb_dom) js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt
        hebt hect hne hsum_f hid_ok.1 hid_ok.2
        (fun hW0z ⟨u0, hu0_uniq⟩ v _ hv3 => by
          have hsum_only : ∀ (L : List ℕ) (hL : L.length = M - 1),
              (∀ w : Fin (M - 1), w ≠ u0 → L[w.val]'(by clear * - w hL; omega) = 0) → L.sum = L[u0.val]'(by clear * - u0 hL; omega) := fun L hL hz => by
            have hof : L = List.ofFn (fun x : Fin (M - 1) => L[x.val]'(by clear * - x hL; omega)) := by
              apply List.ext_getElem (by simp [hL]); intro i hi _; simp
            have hsum_of : L.sum = (List.ofFn (fun x : Fin (M - 1) => L[x.val]'(by clear * - x hL; omega))).sum := congrArg List.sum hof
            rw [hsum_of, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
            simp [Finset.sum_eq_zero (fun w hw => hz w (Finset.ne_of_mem_erase hw))]
          have hebu : ebi.sum = ebi[u0.val]'(hebl.symm ▸ u0.isLt) := hsum_only ebi hebl (fun w hw => by have := hu0_uniq w hw; clear * - this; omega)
          have hecu : eci.sum = eci[u0.val]'(hecl.symm ▸ u0.isLt) := hsum_only eci hecl (fun w hw => by have := hu0_uniq w hw; clear * - this; omega)
          have hle2 := hW_le2 u0.val u0.isLt
          have hE2 : b₁ + c₁ = 2 := by clear * - hebu hecu hle2 hebt hect hW0z hb1 hc1; omega
          have h2 := hid_ok.2 v (by rcases hv3 with h | h; exact Or.inl h; exact Or.inr (Or.inl h))
          exact ⟨by clear * - h2 hE2 hsum_f hp2 hpq hq3 hqt hMt1 hM3; omega, fun h3 => by clear * - hE2 h3; omega⟩)
        (hswap_b_lex cf hcfl h2D_c2 rfl) (hswap_c_lex bf hbfl h2D_b2 rfl) hd00_W0 hna3 hd
    · have hbad_ex : ∃ u : Fin (M - 1),
          1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) +
            (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) > (t - M) + q - 1 ∨
          ((3 ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg ∨
            3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg ∨
            (0 < d00 ∧ 4 ≤ M ∧
              (((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).ops ++ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length = 0)) ∧
          2 * ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) >
            s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁)) := by
        by_contra h; push Not at h; exact hid_ok ⟨fun u => (h u).1, fun u hc => (h u).2 hc⟩
      rcases hbad_ex with ⟨u, hu_fail_ext⟩
      have hWu_le : 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
        have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (by clear * - u hebl; omega))
        have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (by clear * - u hecl; omega))
        have h3 := hW_le2 u.val u.isLt; clear * - h1 h2 h3 hebt hect; omega
      have hu_fail : (1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) +
            (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) > (t - M) + q - 1 ∧
            2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2) ∨
          2 * ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) >
            s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁) :=
        hu_fail_ext.imp (fun h => ⟨h, hWu_le⟩) (fun h => h.2)
      have hsr_b : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
          (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (cf[1]'(s5_lt1_len hcfl hM3)).deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg ∧
            (cf[2]'(by clear * - hM3 hcfl; omega)).deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg) :=
        ⟨hsr, fun h3 => ⟨by clear * - h3 hsrb; omega, by clear * - h3 hsrc; omega,
          hc_dom _ (List.getElem_mem _), hc_dom _ (List.getElem_mem _)⟩⟩
      have hsr_c : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
          (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (bf[1]'(s5_lt1_len hbfl hM3)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
            (bf[2]'(by clear * - hM3 hbfl; omega)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg) :=
        ⟨hsr, fun h3 => ⟨by clear * - h3 hsrb; omega, by clear * - h3 hsrc; omega,
          hb_dom _ (List.getElem_mem _), hb_dom _ (List.getElem_mem _)⟩⟩
      let Bu := (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF
      let B0 := (bf[0]'(s5_lt0_len hbfl hM3)).dF
      let Cu := (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF
      let C0_d := (cf[0]'(s5_lt0_len hcfl hM3)).dF
      have hB_le : B0 + Bu ≤ s5ItemsDF bf := hsum_dF bf hbfl u
      have hC_le : C0_d + Cu ≤ s5ItemsDF cf := hsum_dF cf hcfl u
      have hR_lb : M + 2 * s5ItemsDF bf + 2 * s5ItemsDF cf + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1 := by
        clear * - hM3 hpq hq3 hqt hMt1 hsum_f; omega
      have hu_big : 2 * (Bu + Cu) > s5ItemsDF bf + s5ItemsDF cf := by
        rcases hu_fail with ⟨hgt, hWu⟩ | hbig
        · by_cases hq4 : 4 ≤ q; · clear * - hgt hWu hR_lb hq4 hM3; omega
          by_cases ht5 : 5 ≤ t; · clear * - hgt hWu hR_lb hq3 ht5 hM3; omega
          have hD1 : s5ItemsDF bf + s5ItemsDF cf ≤ 1 := by clear * - hsum_f hp2 hpq hq3 hq4 ht5 hMt1 hM3 hb1 hc1; omega
          have hW2 : ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) ≤ 2 := by
            have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (by clear * - u hebl; omega))
            have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (by clear * - u hecl; omega))
            clear * - h1 h2 hebt hect hsum_f hp2 hpq hq3 hq4 ht5 hMt1 hM3 hD0; omega
          clear * - hgt hD1 hW2 hq3 hq4 ht5 hMt1 hM3; omega
        · clear * - hbig hb1 hc1; omega
      have hrun_b := fun hbu3 hneed h2D_u h2D_u_sh =>
        s5_F3A_dm2_run_b hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 bf cf hbfl hcfl hbflex hcflex
          hbf_all hbf0 hcf_all hcf0 h2_b h2_c hsum1 hsum2 hsum_f hsrb h2D_b2 h2D_c2 hna3 hsr_b
          u ⟨ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt), hu_fail⟩
          hu_big hbu3 hneed h2D_u h2D_u_sh hd
      have hrun_c := fun hcu3 hneed h2D_u h2D_u_sh =>
        s5_F3A_dm2_run_c hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 bf cf hbfl hcfl hbflex hcflex
          hbf_all hbf0 hcf_all hcf0 h2_b h2_c hsum1 hsum2 hsum_f hsrc h2D_b2 h2D_c2 hna3 hsr_c
          u ⟨ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt), hu_fail⟩
          hu_big hcu3 hneed h2D_u h2D_u_sh hd
      by_cases hbu2 : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg = 2
      · have hB2u := h2D_b2 (u.val + 1) (by clear * - u; omega) hbu2
        have hBu_le : Bu ≤ s5ItemsDF bf := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
        by_cases hcu2 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = 2
        · have hC2u := h2D_c2 (u.val + 1) (by clear * - u; omega) hcu2
          have hCu_le : Cu ≤ s5ItemsDF cf := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
          have hptu := hpt u.val u.isLt
          have hWz : ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt) = 0 := by clear * - hptu hbu2 hcu2; omega
          have hcost_u_ok : 1 + (Bu + Cu) + (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1 := by
            have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
            clear * - hWz hB2u hBu_le hC2u hCu_le hsum_f h3pq hp2 hpq hq3 hqt hMt1 hM3 hb1 hc1; omega
          rcases hu_fail_ext with hgt | ⟨hcond, hbig⟩
          · exact (not_lt.mpr hcost_u_ok hgt).elim
          · rcases hcond with hb3 | hc3 | ⟨hd00_pos, hM4, hu1_z⟩
            · exact (by clear * - hbu2 hb3; omega)
            · exact (by clear * - hcu2 hc3; omega)
            · have hbu1_0 : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).u1 = 0 := by
                have hfl : ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length = 0 := by
                  rw [List.filter_append, List.length_append] at hu1_z; clear * - hu1_z; omega
                exact hfl
              have hcu1_0 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).u1 = 0 := by
                have hfl : ((cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length = 0 := by
                  rw [List.filter_append, List.length_append] at hu1_z; clear * - hu1_z; omega
                exact hfl
              have h4 : (bf[0]'(s5_lt0_len4 hbfl hM4)).deg ≤ 4 ∨ (cf[0]'(s5_lt0_len4 hcfl hM4)).deg ≤ 4 := by
                rcases hdeg2_u1z with hbz | hcz | hb4 | hc4
                · exfalso; have h0 := hbz _ (List.getElem_mem _) hbu2 hbu1_0; clear * - h0 hC2u hbig hb1 hc1; omega
                · exfalso; have h0 := hcz _ (List.getElem_mem _) hcu2 hcu1_0; clear * - h0 hB2u hbig hb1 hc1; omega
                · exact Or.inl hb4
                · exact Or.inr hc4
              exact s5_F3A_dm2_deg2_both_swap hM4 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 bf cf hbfl hcfl
                hbf_all hcf_all h2_b h2_c hb_dom hc_dom js je di ebi eci hdil hebl hecl hdt hb0e hc0e
                hpt hebt hect hne hdom_d00 hsum_f hd00_pos u hbu2 hcu2 hB2u hC2u hbig h4 hd
        · have hcu3 : 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg := by
            have := hc2 _ (List.getElem_mem (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hcu2; omega
          rcases s5_F3A_dm2_wu_deg2 hM3 hb1 hc1 bf cf hbfl hcfl hbpw hcpw hsrc js je di ebi eci
              hdil hebl hecl hdt hb0e hc0e hpt hebt hect hne hdom_d00 hW_le2 u hbu2 with
            ⟨hWu_M3, hWu_M4, hWu_leb1⟩
          have hR3 : 3 ≤ (t - M) + q - 1 := by clear * - hq3 hMt1; omega
          have h2D_u_c : 2 * (Bu + C0_d) ≤ s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁) := by
            rcases hu_fail with ⟨hgt, hWu_l⟩ | hbig
            · by_cases hM3_eq : M = 3
              · have hWu := hWu_M3 hM3_eq
                clear * - hB2u hB_le hC_le hgt hWu hWu_leb1 hu_big hR_lb hR3 hb1 hc1 hM3_eq; omega
              · by_cases hM4_eq : M = 4
                · have hWu := hWu_M4 hM4_eq
                  clear * - hB2u hB_le hC_le hgt hWu hWu_leb1 hu_big hR_lb hR3 hb1 hc1 hM4_eq; omega
                · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
                  clear * - hB2u hB_le hC_le hgt hWu_l hWu_leb1 hu_big hR_lb hR3 hb1 hc1 hM5; omega
            · clear * - hB2u hB_le hC_le hbig hu_big hb1 hc1; omega
          have h2D_u_c_sh : 2 + (Bu + C0_d) ≤ (t - M) + q - 1 ∧ (3 ≤ b₁ + c₁ → 3 + (Bu + C0_d) ≤ (t - M) + q - 1) := by
            refine ⟨?_, fun hE3 => ?_⟩
            · rcases hu_fail with ⟨hgt, hWu_l⟩ | hbig
              · by_cases hM3_eq : M = 3
                · have hWu := hWu_M3 hM3_eq
                  clear * - hB2u hB_le hC_le hgt hWu hWu_leb1 hu_big hR_lb hR3 hb1 hc1 hM3_eq; omega
                · by_cases hM4_eq : M = 4
                  · have hWu := hWu_M4 hM4_eq
                    clear * - hB2u hB_le hC_le hgt hWu hWu_leb1 hu_big hR_lb hR3 hb1 hc1 hM4_eq; omega
                  · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
                    clear * - hB2u hB_le hC_le hgt hWu_l hWu_leb1 hu_big hR_lb hR3 hb1 hc1 hM5; omega
              · clear * - hB2u hB_le hC_le hbig hu_big hR_lb hR3 hb1 hc1 hM3; omega
            · rcases hu_fail with ⟨hgt, hWu_l⟩ | hbig
              · by_cases hM3_eq : M = 3
                · have hWu := hWu_M3 hM3_eq
                  clear * - hB2u hB_le hC_le hgt hWu hWu_leb1 hu_big hR_lb hR3 hb1 hc1 hE3 hM3_eq; omega
                · by_cases hM4_eq : M = 4
                  · have hWu := hWu_M4 hM4_eq
                    clear * - hB2u hB_le hC_le hgt hWu hWu_leb1 hu_big hR_lb hR3 hb1 hc1 hE3 hM4_eq; omega
                  · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
                    clear * - hB2u hB_le hC_le hgt hWu_l hWu_leb1 hu_big hR_lb hR3 hb1 hc1 hE3 hM5; omega
              · clear * - hB2u hB_le hC_le hbig hu_big hR_lb hR3 hb1 hc1 hE3 hM3; omega
          exact hrun_c hcu3 (fun _ _ _ _ _ ebi'' eci'' hebl'' hecl'' _ _ hpt_b _ hect'' _ _ _ _ => by
            have heb0'' : ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 := by clear * - hpt_b hbu2; omega
            have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (hecl''.symm ▸ u.isLt))
            have hWc_le : ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt) ≤ b₁ := by
              clear * - heb0'' hcle hect''; omega
            rcases hu_fail with ⟨hgt, hWu_l⟩ | hbig
            · by_cases hM3_eq : M = 3
              · have hWu := hWu_M3 hM3_eq
                clear * - hB2u hB_le hC_le hgt hWu hWu_leb1 hWc_le hu_big hR_lb hR3 hb1 hc1 hM3_eq; omega
              · by_cases hM4_eq : M = 4
                · have hWu := hWu_M4 hM4_eq
                  clear * - hB2u hB_le hC_le hgt hWu hWu_leb1 hWc_le hu_big hR_lb hR3 hb1 hc1 hM4_eq; omega
                · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
                  clear * - hB2u hB_le hC_le hgt hWu_l hWu_leb1 hWc_le hu_big hR_lb hR3 hb1 hc1 hM5; omega
            · clear * - hB2u hB_le hC_le hbig hWc_le hR_lb hR3 hb1 hc1 hM3; omega) h2D_u_c h2D_u_c_sh
      · have hbu3 : 3 ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg := by
          have := hb2 _ (List.getElem_mem (n := u.val + 1) (by clear * - u hbfl; omega)); clear * - this hbu2; omega
        by_cases hcu2 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = 2
        · have hC2u := h2D_c2 (u.val + 1) (by clear * - u; omega) hcu2
          have hCu_le : Cu ≤ s5ItemsDF cf := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem _))
          rcases s5_F3A_dm2_wu_deg2 hM3 hc1 hb1 cf bf hcfl hbfl hcpw hbpw hsrb je js di eci ebi
              hdil hecl hebl (by clear * - hdt; omega) hc0e hb0e (fun i hi => ⟨(hpt i hi).2, (hpt i hi).1⟩)
              hect hebt (fun h1 h2 => (hne h2 h1).symm)
              (fun h0 i hi => by have := hdom_d00 h0 i hi; clear * - this; omega)
              (fun i hi => by have := hW_le2 i hi; clear * - this; omega) u hcu2 with
            ⟨hWu_M3, hWu_M4, hWu_lec1⟩
          have hR3 : 3 ≤ (t - M) + q - 1 := by clear * - hq3 hMt1; omega
          have h2D_u_b : 2 * (B0 + Cu) ≤ s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁) := by
            rcases hu_fail with ⟨hgt, hWu_l⟩ | hbig
            · by_cases hM3_eq : M = 3
              · have hWu := hWu_M3 hM3_eq
                clear * - hC2u hC_le hB_le hgt hWu hWu_lec1 hu_big hR_lb hR3 hb1 hc1 hM3_eq; omega
              · by_cases hM4_eq : M = 4
                · have hWu := hWu_M4 hM4_eq
                  clear * - hC2u hC_le hB_le hgt hWu hWu_lec1 hu_big hR_lb hR3 hb1 hc1 hM4_eq; omega
                · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
                  clear * - hC2u hC_le hB_le hgt hWu_l hWu_lec1 hu_big hR_lb hR3 hb1 hc1 hM5; omega
            · clear * - hC2u hC_le hB_le hbig hu_big hb1 hc1; omega
          have h2D_u_b_sh : 2 + (B0 + Cu) ≤ (t - M) + q - 1 ∧ (3 ≤ b₁ + c₁ → 3 + (B0 + Cu) ≤ (t - M) + q - 1) := by
            refine ⟨?_, fun hE3 => ?_⟩
            · rcases hu_fail with ⟨hgt, hWu_l⟩ | hbig
              · by_cases hM3_eq : M = 3
                · have hWu := hWu_M3 hM3_eq
                  clear * - hC2u hC_le hB_le hgt hWu hWu_lec1 hu_big hR_lb hR3 hb1 hc1 hM3_eq; omega
                · by_cases hM4_eq : M = 4
                  · have hWu := hWu_M4 hM4_eq
                    clear * - hC2u hC_le hB_le hgt hWu hWu_lec1 hu_big hR_lb hR3 hb1 hc1 hM4_eq; omega
                  · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
                    clear * - hC2u hC_le hB_le hgt hWu_l hWu_lec1 hu_big hR_lb hR3 hb1 hc1 hM5; omega
              · clear * - hC2u hC_le hB_le hbig hu_big hR_lb hR3 hb1 hc1 hM3; omega
            · rcases hu_fail with ⟨hgt, hWu_l⟩ | hbig
              · by_cases hM3_eq : M = 3
                · have hWu := hWu_M3 hM3_eq
                  clear * - hC2u hC_le hB_le hgt hWu hWu_lec1 hu_big hR_lb hR3 hb1 hc1 hE3 hM3_eq; omega
                · by_cases hM4_eq : M = 4
                  · have hWu := hWu_M4 hM4_eq
                    clear * - hC2u hC_le hB_le hgt hWu hWu_lec1 hu_big hR_lb hR3 hb1 hc1 hE3 hM4_eq; omega
                  · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
                    clear * - hC2u hC_le hB_le hgt hWu_l hWu_lec1 hu_big hR_lb hR3 hb1 hc1 hE3 hM5; omega
              · clear * - hC2u hC_le hB_le hbig hu_big hR_lb hR3 hb1 hc1 hE3 hM3; omega
          exact hrun_b hbu3 (fun _ _ _ _ _ ebi' eci' hebl' hecl' _ _ hpt_c hebt' _ _ _ _ _ => by
            have hec0' : eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0 := by clear * - hpt_c hcu2; omega
            have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (hebl'.symm ▸ u.isLt))
            have hWb_le : ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ c₁ := by
              clear * - hec0' hble hebt'; omega
            rcases hu_fail with ⟨hgt, hWu_l⟩ | hbig
            · by_cases hM3_eq : M = 3
              · have hWu := hWu_M3 hM3_eq
                clear * - hC2u hC_le hB_le hgt hWu hWu_lec1 hWb_le hu_big hR_lb hR3 hb1 hc1 hM3_eq; omega
              · by_cases hM4_eq : M = 4
                · have hWu := hWu_M4 hM4_eq
                  clear * - hC2u hC_le hB_le hgt hWu hWu_lec1 hWb_le hu_big hR_lb hR3 hb1 hc1 hM4_eq; omega
                · have hM5 : 5 ≤ M := by clear * - hM3 hM3_eq hM4_eq; omega
                  clear * - hC2u hC_le hB_le hgt hWu_l hWu_lec1 hWb_le hu_big hR_lb hR3 hb1 hc1 hM5; omega
            · clear * - hC2u hC_le hB_le hbig hWb_le hR_lb hR3 hb1 hc1 hM3; omega) h2D_u_b h2D_u_b_sh
        · have hcu3 : 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg := by
            have := hc2 _ (List.getElem_mem (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hcu2; omega
          have hWb_max : ∀ d00' ds' de' eb0' ec0' (ebi' eci' : List ℕ)
              (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1), d00' + ds' + de' ≤ sr →
              3 + d00' + de' + ec0' = (cf[0]'(s5_lt0_len hcfl hM3)).deg →
              2 + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg →
              eb0' + ebi'.sum = c₁ → ec0' + eci'.sum = b₁ →
              (0 < d00' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
              2 * (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2) := by
            intro d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u'
            have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (hebl'.symm ▸ u.isLt))
            have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (hecl'.symm ▸ u.isLt))
            have hc_le := hc_dom _ (List.getElem_mem (n := u.val + 1) (by clear * - u hcfl; omega))
            by_cases hdp : 0 < d00' + de'
            · rcases hxor_u' hdp with hz | hz
              · apply le_max_of_le_right; clear * - hz hcle hsr_le hc0e' hpt_c hc_le hect' hsrc hM3; omega
              · apply le_max_of_le_left; clear * - hz hble hebt'; omega
            · apply le_max_of_le_left; clear * - hdp hble hcle hc0e' hpt_c hc_le hebt' hect'; omega
          have hWc_max : ∀ d00'' ds'' de'' eb0'' ec0'' (ebi'' eci'' : List ℕ)
              (hebl'' : ebi''.length = M - 1) (hecl'' : eci''.length = M - 1), d00'' + ds'' + de'' ≤ sr →
              3 + d00'' + ds'' + eb0'' = (bf[0]'(s5_lt0_len hbfl hM3)).deg →
              2 + ebi''[u.val]'(hebl''.symm ▸ u.isLt) ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg →
              eb0'' + ebi''.sum = c₁ → ec0'' + eci''.sum = b₁ →
              (0 < d00'' + ds'' → ebi''[u.val]'(hebl''.symm ▸ u.isLt) = 0 ∨ eci''[u.val]'(hecl''.symm ▸ u.isLt) = 0) →
              2 * (ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt)) ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2) := by
            intro d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u''
            have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := u.val) (hebl''.symm ▸ u.isLt))
            have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (hecl''.symm ▸ u.isLt))
            have hb_le := hb_dom _ (List.getElem_mem (n := u.val + 1) (by clear * - u hbfl; omega))
            by_cases hdp : 0 < d00'' + ds''
            · rcases hxor_u'' hdp with hz | hz
              · apply le_max_of_le_left; clear * - hz hcle hect''; omega
              · apply le_max_of_le_right; clear * - hz hble hsr_le hb0e'' hpt_b hb_le hebt'' hsrb hM3; omega
            · apply le_max_of_le_left; clear * - hdp hble hcle hb0e'' hpt_b hb_le hebt'' hect''; omega
          have hM3_deg_eq : M = 3 → 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) = b₁ + c₁ + 2 →
              (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg = (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
              (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = (cf[0]'(s5_lt0_len hcfl hM3)).deg := fun hM3_eq htight => by
            have hptu := hpt u.val u.isLt
            have hW2 := hW_le2 u.val u.isLt
            have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (by clear * - u hebl; omega))
            have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (by clear * - u hecl; omega))
            have hd00 : d00 = 0 := by
              by_contra hne0
              have hdom := hdom_d00 (by clear * - hne0; omega) u.val u.isLt
              clear * - hdom h1 h2 hebt hect htight; omega
            have hb_le := hb_dom _ (List.getElem_mem (n := u.val + 1) (by clear * - u hbfl; omega))
            have hc_le := hc_dom _ (List.getElem_mem (n := u.val + 1) (by clear * - u hcfl; omega))
            have hdsde0 : ds = 0 ∧ de = 0 := by
              by_contra hne0
              rcases hxor (by clear * - hne0; omega) u.val u.isLt with hz | hz
              · clear * - hd00 hz hW2 h1 h2 hebt hect htight hptu hc0e hc_le hdt hsrc hM3_eq; omega
              · clear * - hd00 hz hW2 h1 h2 hebt hect htight hptu hb0e hb_le hdt hsrb hM3_eq; omega
            rcases hdsde0 with ⟨hds0, hde0⟩
            simp only [hd00, hds0, hde0, ite_self, add_zero] at hptu hb0e hc0e
            clear * - hW2 h1 h2 hebt hect htight hptu hb0e hc0e hb_le hc_le; omega
          let Wb_cap := if M = 3 ∧ 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) = b₁ + c₁ + 2
            then (b₁ + c₁ + 2) / 2 else (max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2)) / 2
          let Wc_cap := if M = 3 ∧ 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) = b₁ + c₁ + 2
            then (b₁ + c₁ + 2) / 2 else (max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2)) / 2
          have hWb_ub : 2 * Wb_cap ≤ max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2) := by
            dsimp only [Wb_cap]; split_ifs with ht3
            · apply le_max_of_le_left; clear * - hb1 hc1; omega
            · exact Nat.mul_div_le _ 2
          have hWc_ub : 2 * Wc_cap ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2) := by
            dsimp only [Wc_cap]; split_ifs with ht3
            · apply le_max_of_le_left; clear * - hb1 hc1; omega
            · exact Nat.mul_div_le _ 2
          have hWb_cap_ge2 : 2 ≤ Wb_cap := by dsimp only [Wb_cap]; split_ifs <;> (clear * - hb1 hc1; omega)
          have hWc_cap_ge2 : 2 ≤ Wc_cap := by dsimp only [Wc_cap]; split_ifs <;> (clear * - hb1 hc1; omega)
          by_cases hb_fits : 1 + (B0 + Cu) + Wb_cap ≤ (t - M) + q - 1 ∧
              2 * (B0 + Cu) ≤ s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁)
          · exact hrun_b hbu3 (fun d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u' hb0e' hpt_b hM3_x => by
              by_cases ht3 : M = 3 ∧ 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) = b₁ + c₁ + 2
              · have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (hebl'.symm ▸ u.isLt))
                have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (hecl'.symm ▸ u.isLt))
                have hdeq := hM3_deg_eq ht3.1 ht3.2
                have h2le : 2 * (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
                  by_cases hdp : 0 < d00' + ds' + de'
                  · rcases hM3_x ht3.1 hdp with hz | hz
                    · clear * - hz hcle hsr_le hc0e' hpt_c hdeq hect' hsrc ht3; omega
                    · clear * - hz hble hsr_le hb0e' hpt_b hdeq hebt' hsrb ht3; omega
                  · clear * - hdp hble hcle hb0e' hc0e' hpt_b hpt_c hdeq hebt' hect'; omega
                have hb_ok' := hb_fits.1; dsimp only [Wb_cap] at hb_ok'; rw [if_pos ht3] at hb_ok'
                clear * - hb_ok' h2le; omega
              · have hM := hWb_max d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u'
                have hb_ok' := hb_fits.1; dsimp only [Wb_cap] at hb_ok'; rw [if_neg ht3] at hb_ok'
                clear * - hb_ok' hM; omega) hb_fits.2
              ⟨by clear * - hb_fits hWb_cap_ge2; omega, fun _ => by clear * - hb_fits hWb_cap_ge2; omega⟩
          · have hc_both : 1 + (Bu + C0_d) + Wc_cap ≤ (t - M) + q - 1 ∧
                2 * (Bu + C0_d) ≤ s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁) := by
              by_cases hb_f : 1 + (B0 + Cu) + Wb_cap ≤ (t - M) + q - 1
              · have h2D_gt : ¬ (2 * (B0 + Cu) ≤ s5ItemsDF bf + s5ItemsDF cf + (b₁ + c₁)) := fun h => hb_fits ⟨hb_f, h⟩
                exact ⟨by clear * - h2D_gt hWc_ub hB_le hC_le hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega,
                  by clear * - h2D_gt hB_le hC_le; omega⟩
              · have hor := s5_dm2_swap_u_or hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 (by clear * - hsum_f; omega) rfl hB_le hC_le hu_fail
                  hWb_ub hWc_ub (fun h3 htight =>
                    ⟨by simp only [Wb_cap, h3, htight, and_self, ↓reduceIte]; exact Nat.mul_div_le _ 2,
                     by simp only [Wc_cap, h3, htight, and_self, ↓reduceIte]; exact Nat.mul_div_le _ 2⟩)
                exact ⟨hor.resolve_left hb_f, by clear * - hb_f hWb_ub hB_le hC_le hsum_f hp2 hpq hq3 hqt hMt1 hb1 hc1 hM3; omega⟩
            exact hrun_c hcu3 (fun d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u'' hc0e'' hpt_c hM3_x => by
              by_cases ht3 : M = 3 ∧ 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) = b₁ + c₁ + 2
              · have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := u.val) (hebl''.symm ▸ u.isLt))
                have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (hecl''.symm ▸ u.isLt))
                have hdeq := hM3_deg_eq ht3.1 ht3.2
                have h2le : 2 * (ebi''[u.val]'(hebl''.symm ▸ u.isLt) + eci''[u.val]'(hecl''.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
                  by_cases hdp : 0 < d00'' + ds'' + de''
                  · rcases hM3_x ht3.1 hdp with hz | hz
                    · clear * - hz hcle hsr_le hc0e'' hpt_c hdeq hect'' hsrc ht3; omega
                    · clear * - hz hble hsr_le hb0e'' hpt_b hdeq hebt'' hsrb ht3; omega
                  · clear * - hdp hble hcle hb0e'' hc0e'' hpt_b hpt_c hdeq hebt'' hect''; omega
                have hc_ok' := hc_both.1; dsimp only [Wc_cap] at hc_ok'; rw [if_pos ht3] at hc_ok'
                clear * - hc_ok' h2le; omega
              · have hM := hWc_max d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u''
                have hc_ok' := hc_both.1; dsimp only [Wc_cap] at hc_ok'; rw [if_neg ht3] at hc_ok'
                clear * - hc_ok' hM; omega) hc_both.2
              ⟨by clear * - hc_both hWc_cap_ge2; omega, fun _ => by clear * - hc_both hWc_cap_ge2; omega⟩



private lemma fin_sum_eq_list_map_sum {α β : Type*} [AddCommMonoid β] {M : ℕ} (f : Fin M → α) (g : α → β) :
    (∑ i : Fin M, g (f i)) = ((List.ofFn f).map g).sum := by
  rw [List.map_ofFn, List.sum_ofFn]; rfl

private theorem main_proof : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro n p q t sr b₁ c₁ D O
  dsimp only
  intro hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDO hlex hD0 hs1 hs2 hsumf hsrc hsrb h2D hu1z hn33 hna3 hsr
  let bi (i : Fin (n + 3)) : S5Item := ⟨D true i, (O true i).map (mkDummyOp true)⟩
  let ci (i : Fin (n + 3)) : S5Item := ⟨D false i, (O false i).map (mkDummyOp false)⟩
  let bf : List S5Item := List.ofFn bi
  let cf : List S5Item := List.ofFn ci
  have hbfl : bf.length = n + 3 := List.length_ofFn
  have hcfl : cf.length = n + 3 := List.length_ofFn
  have hM3 : 3 ≤ n + 3 := by omega
  have hbi_p : ∀ i, s5OpsValid true (bi i).ops ∧ (bi i).ops.map s5OpDF = O true i ∧
      (∀ op ∈ (bi i).ops, ∀ y k, op ≠ S5Op.partC y k) := fun i =>
    mkDummyOps_props true (O true i) (fun x hx => ((hDO true i).2 x hx).1)
  have hci_p : ∀ i, s5OpsValid false (ci i).ops ∧ (ci i).ops.map s5OpDF = O false i ∧
      (∀ op ∈ (ci i).ops, ∀ y k, op ≠ S5Op.partC y k) := fun i =>
    mkDummyOps_props false (O false i) (fun x hx => ((hDO false i).2 x hx).1)
  have hOps_df : ∀ ops, s5OpsDF ops = (ops.map s5OpDF).sum := fun ops => by
    induction ops with | nil => rfl | cons a tl ih => simp [s5OpsDF, ih]
  have hOps_u1 : ∀ (ops : List S5Op), (ops.filter (fun op => decide (s5OpDF op = 1))).length = (ops.map s5OpDF).count 1 := fun ops => by
    induction ops with | nil => rfl | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]; by_cases h1 : s5OpDF a = 1 <;> simp [h1, ih]
  have hbi_df : ∀ i, (bi i).dF = (O true i).sum := fun i => by rw [S5Item.dF, hOps_df, (hbi_p i).2.1]
  have hci_df : ∀ i, (ci i).dF = (O false i).sum := fun i => by rw [S5Item.dF, hOps_df, (hci_p i).2.1]
  have hbi_u1 : ∀ i, (bi i).u1 = (O true i).count 1 := fun i => by rw [S5Item.u1, s5ItemU1, hOps_u1, (hbi_p i).2.1]
  have hci_u1 : ∀ i, (ci i).u1 = (O false i).count 1 := fun i => by rw [S5Item.u1, s5ItemU1, hOps_u1, (hci_p i).2.1]
  have hbf_df : s5ItemsDF bf = ∑ i : Fin (n + 3), (O true i).sum := by
    rw [s5ItemsDF, ← fin_sum_eq_list_map_sum bi S5Item.dF]; exact Finset.sum_congr rfl (fun i _ => hbi_df i)
  have hcf_df : s5ItemsDF cf = ∑ i : Fin (n + 3), (O false i).sum := by
    rw [s5ItemsDF, ← fin_sum_eq_list_map_sum ci S5Item.dF]; exact Finset.sum_congr rfl (fun i _ => hci_df i)
  have hbf_all : ∀ it ∈ bf, it.valid true := fun it hit => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨(hDO true i).1, (hbi_p i).1⟩
  have hcf_all : ∀ it ∈ cf, it.valid false := fun it hit => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨(hDO false i).1, (hci_p i).1⟩
  have hbflex : List.Pairwise s5LexItems bf := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [bf, List.getElem_ofFn, s5LexItems, hbi_df]
    exact hlex true ⟨i, by clear * - hi hbfl; omega⟩ ⟨j, by clear * - hj hbfl; omega⟩ hij
  have hcflex : List.Pairwise s5LexItems cf := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [cf, List.getElem_ofFn, s5LexItems, hci_df]
    exact hlex false ⟨i, by clear * - hi hcfl; omega⟩ ⟨j, by clear * - hj hcfl; omega⟩ hij
  have hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg := by simpa [bf, bi] using hD0 true
  have hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg := by simpa [cf, ci] using hD0 false
  have hsb : (bf.map S5Item.deg).sum = ∑ i : Fin (n + 3), D true i := by
    rw [← fin_sum_eq_list_map_sum bi S5Item.deg]
  have hsc : (cf.map S5Item.deg).sum = ∑ i : Fin (n + 3), D false i := by
    rw [← fin_sum_eq_list_map_sum ci S5Item.deg]
  have hdc : s5DcapAll bf cf = (∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2)) - 1 := by
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
    have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin (n + 3), min (D true i - 2) (D false i - 2) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, bf, cf, bi, ci]
    rw [h2] at h1; clear * - h1; omega
  have hcert := s5_F3A_terminal_Dm2_gen (d := p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
    hM3 hp2 hpq hq3 hqt hb1 hc1 bf cf hbfl hcfl hbflex hcflex hbf_all hbf0 hcf_all hcf0
    (fun it hit op hop => by
      rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
      have hm : s5OpDF op ∈ O true i := by rw [← (hbi_p i).2.1]; exact List.mem_map_of_mem hop
      exact ((hDO true i).2 _ hm).2)
    (fun it hit op hop => by
      rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
      have hm : s5OpDF op ∈ O false i := by rw [← (hci_p i).2.1]; exact List.mem_map_of_mem hop
      exact ((hDO false i).2 _ hm).2)
    (by rw [hsb]; exact hs1) (by rw [hsb, hsc]; exact hs2) (by rw [hbf_df, hcf_df]; exact hsumf) hsrc hsrb
    (fun i hi h2 => by simp only [bf, List.getElem_ofFn, hbi_df, hbf_df] at h2 ⊢; exact h2D true ⟨i, hi⟩ h2)
    (fun i hi h2 => by simp only [cf, List.getElem_ofFn, hci_df, hcf_df] at h2 ⊢; exact h2D false ⟨i, hi⟩ h2)
    (by rcases hu1z with ⟨s, hs⟩ | hb4 | hc4
        · cases s
          · exact Or.inr (Or.inl fun it hit h2 hu0 => by
              rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
              rw [hci_u1] at hu0; rw [hci_df, hs i h2 hu0]; rfl)
          · exact Or.inl (fun it hit h2 hu0 => by
              rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
              rw [hbi_u1] at hu0; rw [hbi_df, hs i h2 hu0]; rfl)
        · exact Or.inr (Or.inr (Or.inl (by simpa [bf, bi] using hb4)))
        · exact Or.inr (Or.inr (Or.inr (by simpa [cf, ci] using hc4))))
    (by rw [hbf_df, hcf_df]; simpa [bf, cf, bi, ci] using hn33)
    (fun ⟨hb3, hc3, hsr', hb1', hc1'⟩ => hna3 ⟨fun s i => by
      cases s
      · exact hc3 (ci i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      · exact hb3 (bi i) (List.mem_ofFn.mpr ⟨i, rfl⟩), hsr', hb1', hc1'⟩)
    (by rw [hdc]; exact hsr) rfl
  rcases hcert n bf cf hbfl hcfl rfl rfl ⟨hMt1, hMpq⟩ (fun it hit op hop y k => by
      rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact (hbi_p i).2.2 op hop y k) with
    ⟨π, d0, e0, k0, m, j, di, ek, P, tg, hlen, hd0, hj, hsr_e, hk_t, hk_f, hdeg0, hdegI, hforb, hm, hF0, hF1, hF2, hW⟩
  have ho_eq : ∀ s i, (if s then bf[(π true i).val]'(by omega) else cf[(π false i).val]'(by omega)).ops.map s5OpDF = O s (π s i) := fun s i => by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, cf, List.getElem_ofFn, Fin.eta, (hci_p _).2.1]
    · simp only [↓reduceIte, bf, List.getElem_ofFn, Fin.eta, (hbi_p _).2.1]
  have hd_eq : ∀ s i, (if s then bf[(π true i).val]'(by omega) else cf[(π false i).val]'(by omega)).deg = D s (π s i) := fun s i => by
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, cf, List.getElem_ofFn, Fin.eta, ci]
    · simp only [↓reduceIte, bf, List.getElem_ofFn, Fin.eta, bi]
  exact ⟨π, d0, e0, k0, m, j, di, ek, P, tg,
    fun s i => by rw [← ho_eq s i]; exact hlen s i, hd0, hj, hsr_e, hk_t, hk_f,
    fun s => by rw [← hd_eq s 0]; exact hdeg0 s,
    fun s u => by rw [← hd_eq s u.succ]; exact hdegI s u,
    hforb, hm,
    by simpa [ho_eq] using hF0, by simpa [ho_eq] using hF1, by simpa [ho_eq] using hF2, hW⟩

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2.main_proof
