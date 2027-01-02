import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

-- Proof for aist-zieve-conjecture-three-branch-points.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.H4.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H3
-- Credit: @pokemonlover1234

/-!
# Universal F3-A Low-Regime Dm >= 3 Certificate Producer (Leaf H3)

Constructs dummy valid `S5Op` items realizing the input degree and `dF` weight profiles
and runs `s5_F3A_terminal_Dmge3_on_c` / `s5_F3A_terminal_Dmge3_bswap` to produce the
theta-decomposition certificate.
-/

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3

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


private lemma list_sum_sub2_items (L : List S5Item) (h2 : ∀ it ∈ L, 2 ≤ it.deg) :
    (L.map (fun it => it.deg - 2)).sum + 2 * L.length = (L.map S5Item.deg).sum := by
  induction L with
  | nil => simp
  | cons u us ih =>
    have hu := h2 u (by simp); have hr := ih (fun z hz => h2 z (by simp [hz]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega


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


private def s5ItemsU1 (L : List S5Item) : ℕ :=
  (L.map s5ItemU1).sum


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


private lemma s5g_lt1 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 1 < n := by omega

private lemma s5g_lt2_ge3 {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : 2 < n := by omega

private lemma s5g_lt_pred {M n : ℕ} (h1 : n = M) (h2 : 3 ≤ M) : M - 1 < n := by omega

private abbrev S5Item.u1 (it : S5Item) : ℕ := s5ItemU1 it


private lemma list_cap_alloc : ∀ (caps : List ℕ) (s : ℕ), s ≤ caps.sum →
    ∃ (d : List ℕ) (hd : d.length = caps.length),
      (∀ i (hi : i < caps.length), d[i]'(hd.symm ▸ hi) ≤ caps[i]'hi) ∧ d.sum = s
  | [], s, hs => ⟨[], rfl, fun _ hi => by simp at hi, by simp at hs; exact hs.symm⟩
  | a :: r, s, hs => by
    let d0 := min a s
    rcases list_cap_alloc r (s - d0) (by simp only [List.sum_cons] at hs; dsimp only [d0]; omega) with
      ⟨dr, hdr, hle, hsum⟩
    refine ⟨d0 :: dr, by simp [hdr], fun i hi => ?_, by simp only [List.sum_cons, hsum]; dsimp only [d0]; omega⟩
    cases i with
    | zero => simp only [List.getElem_cons_zero]; dsimp only [d0]; omega
    | succ k => exact hle k (Nat.lt_of_succ_lt_succ hi)


private lemma s5g_min_sum (A B U V : ℕ) :
    min A U + min B V + min (A - min A U) (B - min B V) = min (A + B) (min (A + V) (B + U)) := by
  omega


private lemma s5g_flow3 {x0 y0 x1 y1 x2 y2 : ℕ}
    (hx0 : 1 ≤ x0) (hy0 : 1 ≤ y0) (hx1 : 1 ≤ x1) (hy2 : 1 ≤ y2) :
    (min x0 y0 - 1) + min x1 y1 + min x2 y2 ≤
      min x0 y0 + min x2 y1 +
      max (min (x1 - 1) (y1 - min x2 y1) + min (y2 - 1) (x0 - min x0 y0) +
            min (x1 - 1 - min (x1 - 1) (y1 - min x2 y1)) (y2 - 1 - min (y2 - 1) (x0 - min x0 y0)))
          (min (x1 - 1) (y0 - min x0 y0) + min (y2 - 1) (x2 - min x2 y1) +
            min (x1 - 1 - min (x1 - 1) (y0 - min x0 y0)) (y2 - 1 - min (y2 - 1) (x2 - min x2 y1))) := by
  rw [s5g_min_sum, s5g_min_sum]
  by_cases hxy0 : x0 ≤ y0
  · rw [Nat.min_eq_left hxy0]
    by_cases hxy2 : x2 ≤ y1
    · rw [Nat.min_eq_left hxy2]; omega
    · rw [Nat.min_eq_right (le_of_not_ge hxy2)]; omega
  · rw [Nat.min_eq_right (le_of_not_ge hxy0)]
    by_cases hxy2 : x2 ≤ y1
    · rw [Nat.min_eq_left hxy2]; omega
    · rw [Nat.min_eq_right (le_of_not_ge hxy2)]; omega


private lemma s5g_m3_cap {sr A0 A1 A2 B0 B1 B2 : ℕ}
    (hA : 2 * sr ≤ A0 + A1 + A2) (hB : 2 * sr ≤ B0 + B1 + B2)
    (hA1 : A0 + 1 ≤ A1 ∧ A2 ≤ A1) (hB1 : B0 + 1 ≤ B1 ∧ B2 ≤ B1) :
    let m1 := min A1 B1; let m2 := min A2 B2
    let s1 := min A0 (B2 - m2); let e1 := min B0 (A1 - m1); let z1 := min (A0 - s1) (B0 - e1)
    let s2 := min A0 (B1 - m1); let e2 := min B0 (A2 - m2); let z2 := min (A0 - s2) (B0 - e2)
    sr ≤ m1 + m2 + max (s1 + e1 + z1) (s2 + e2 + z2) := by
  intro m1 m2 s1 e1 z1 s2 e2 z2
  dsimp only [z1, z2, s1, e1, s2, e2]
  rw [s5g_min_sum, s5g_min_sum]
  dsimp only [m1, m2]
  by_cases h1 : A1 ≤ B1
  · rw [Nat.min_eq_left h1]
    by_cases h2 : A2 ≤ B2
    · rw [Nat.min_eq_left h2]; omega
    · rw [Nat.min_eq_right (le_of_not_ge h2)]; omega
  · rw [Nat.min_eq_right (le_of_not_ge h1)]
    by_cases h2 : A2 ≤ B2
    · rw [Nat.min_eq_left h2]; omega
    · rw [Nat.min_eq_right (le_of_not_ge h2)]; omega


private lemma s5g_flow_c {a b c d : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c) (hd : 2 ≤ d) :
    let A := a - 3; let B := b - 3; let C := c - 2; let D := d - 2
    let x1 := min A B; let x3 := min C D
    let x2 := min (B - x1) (C - x3); let y2 := min (A - x1) (D - x3)
    min (b - 3) (c - 3) + min (d - 2) (a - 2) ≤ x1 + x2 + y2 + x3 := by
  intro A B C D x1 x3 x2 y2
  dsimp only [x2, y2, x1, x3, A, B, C, D]
  by_cases hcd : c - 2 ≤ d - 2
  · rw [Nat.min_eq_left hcd]; omega
  · rw [Nat.min_eq_right (le_of_not_ge hcd)]; omega


private lemma s5g_sum_deg_head_tail (L : List S5Item) (hL : 0 < L.length) :
    (L.map S5Item.deg).sum = (L[0]'hL).deg + (L.tail.map S5Item.deg).sum := by
  cases L with | nil => simp at hL | cons _ _ => simp

/-! ###### Part 5g.1: Elementary Non-Nesting, Domination & `all 3` `D_gt1 = 0` Helpers -/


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


private lemma s5g_build_diag_alloc {M sr b₁ c₁ : ℕ} (b_sw c_sw : List S5Item)
    (hM3 : 3 ≤ M) (hbsw_l : b_sw.length = M) (hcsw_l : c_sw.length = M)
    (hb2 : ∀ it ∈ b_sw, 2 ≤ it.deg) (hb0 : 3 ≤ (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg)
    (hc2 : ∀ it ∈ c_sw, 2 ≤ it.deg) (hc0 : 3 ≤ (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg)
    (hsum1 : (b_sw.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_sw.map S5Item.deg).sum + b₁ = (c_sw.map S5Item.deg).sum + c₁)
    (js je : Fin (M - 1)) (s_cap e_cap z_cap : ℕ)
    (hjsne : 0 < s_cap → 0 < e_cap → js ≠ je)
    (hrem : sr ≤ (List.ofFn (fun i : Fin (M - 1) =>
      min ((b_sw[i.val + 1]'(s5_succ_lt hbsw_l i.isLt)).deg - 2)
          ((c_sw[i.val + 1]'(s5_succ_lt hcsw_l i.isLt)).deg - 2))).sum + s_cap + e_cap + z_cap)
    (hs_b0 : s_cap + z_cap ≤ (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg - 3)
    (he_c0 : e_cap + z_cap ≤ (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg - 3)
    (hs_c : s_cap ≤ (c_sw[js.val + 1]'(s5_succ_lt hcsw_l js.isLt)).deg - 2 -
      min ((b_sw[js.val + 1]'(s5_succ_lt hbsw_l js.isLt)).deg - 2)
          ((c_sw[js.val + 1]'(s5_succ_lt hcsw_l js.isLt)).deg - 2))
    (he_b : e_cap ≤ (b_sw[je.val + 1]'(s5_succ_lt hbsw_l je.isLt)).deg - 2 -
      min ((b_sw[je.val + 1]'(s5_succ_lt hbsw_l je.isLt)).deg - 2)
          ((c_sw[je.val + 1]'(s5_succ_lt hcsw_l je.isLt)).deg - 2)) :
    ∃ (d_00 d_start d_end : ℕ) (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_sw[i + 1]'(s5_succ_lt hbsw_l hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_sw[i + 1]'(s5_succ_lt hcsw_l hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
  let caps := List.ofFn (fun i : Fin (M - 1) =>
    min ((b_sw[i.val + 1]'(s5_succ_lt hbsw_l i.isLt)).deg - 2)
        ((c_sw[i.val + 1]'(s5_succ_lt hcsw_l i.isLt)).deg - 2))
  have hcapsl : caps.length = M - 1 := by simp only [caps, List.length_ofFn]
  let sr_int := min sr caps.sum
  rcases list_cap_alloc caps sr_int (Nat.min_le_right _ _) with ⟨d_int, hdil, hd_le, hd_sum⟩
  have hdil' : d_int.length = M - 1 := hdil.trans hcapsl
  let rem := sr - sr_int
  have hrem_le : rem ≤ s_cap + e_cap + z_cap := by dsimp only [rem, sr_int, caps]; clear * - hrem; omega
  let d_start := min rem s_cap
  let d_end := min (rem - d_start) e_cap
  let d_00 := rem - d_start - d_end
  let eb0 := (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg - 3 - d_00 - d_start
  let ec0 := (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg - 3 - d_00 - d_end
  let eb_int := List.ofFn (fun i : Fin (M - 1) =>
    (b_sw[i.val + 1]'(s5_succ_lt hbsw_l i.isLt)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt) - (if i.val = je.val then d_end else 0))
  let ec_int := List.ofFn (fun i : Fin (M - 1) =>
    (c_sw[i.val + 1]'(s5_succ_lt hcsw_l i.isLt)).deg - 2 - d_int[i.val]'(hdil'.symm ▸ i.isLt) - (if i.val = js.val then d_start else 0))
  have hebl' : eb_int.length = M - 1 := by simp only [eb_int, List.length_ofFn]
  have hecl' : ec_int.length = M - 1 := by simp only [ec_int, List.length_ofFn]
  have h0b : 3 + d_00 + d_start + eb0 = (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg := by
    dsimp only [eb0, d_00, d_end, d_start]; clear * - hrem_le hs_b0 hb0; omega
  have h0c : 3 + d_00 + d_end + ec0 = (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg := by
    dsimp only [ec0, d_00, d_end, d_start]; clear * - hrem_le he_c0 hc0; omega
  have hpt : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil'.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl'.symm ▸ hi) =
        (b_sw[i + 1]'(s5_succ_lt hbsw_l hi)).deg ∧
      2 + d_int[i]'(hdil'.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl'.symm ▸ hi) =
        (c_sw[i + 1]'(s5_succ_lt hcsw_l hi)).deg := fun i hi => by
    have hdi := hd_le i (hcapsl.symm ▸ hi)
    simp only [caps, List.getElem_ofFn] at hdi
    have hb_i := hb2 _ (List.getElem_mem (l := b_sw) (n := i + 1) (s5_succ_lt hbsw_l hi))
    have hc_i := hc2 _ (List.getElem_mem (l := c_sw) (n := i + 1) (s5_succ_lt hcsw_l hi))
    simp only [eb_int, ec_int, List.getElem_ofFn]; constructor
    · by_cases hje : i = je.val
      · subst hje; simp only [↓reduceIte]; dsimp only [d_end]; clear * - hdi he_b hb_i; omega
      · simp only [hje, ↓reduceIte]; clear * - hdi hb_i; omega
    · by_cases hjs : i = js.val
      · subst hjs; simp only [↓reduceIte]; dsimp only [d_start]; clear * - hdi hs_c hc_i; omega
      · simp only [hjs, ↓reduceIte]; clear * - hdi hc_i; omega
  have hebt : eb0 + eb_int.sum = c₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) b_sw.tail d_int eb_int je.val d_end
      (by simp [hbsw_l]) hdil' hebl' je.isLt (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).1)
    have hsp := s5g_sum_deg_head_tail b_sw (s5_lt0 hbsw_l hM3)
    clear * - ht hsp h0b hd_sum hsum1 hM3; dsimp only [d_00, d_end, d_start, rem, sr_int] at *; omega
  have hect : ec0 + ec_int.sum = b₁ := by
    have ht := s5_sum_tail_deg_eq (M - 1) c_sw.tail d_int ec_int js.val d_start
      (by simp [hcsw_l]) hdil' hecl' js.isLt (fun i hi => by simpa [List.getElem_tail] using (hpt i hi).2)
    have hsp := s5g_sum_deg_head_tail c_sw (s5_lt0 hcsw_l hM3)
    clear * - ht hsp h0c hd_sum hsum1 hsum2 hM3; dsimp only [d_00, d_end, d_start, rem, sr_int] at *; omega
  refine ⟨d_00, d_start, d_end, d_int, eb_int, ec_int, eb0, ec0, hdil', hebl', hecl',
    by dsimp only [d_00, d_end, d_start, rem, sr_int]; clear * - hd_sum; omega,
    h0b, h0c, hpt, hebt, hect,
    fun h1 h2 => hjsne (by dsimp only [d_start] at h1; clear * - h1; omega) (by dsimp only [d_end] at h2; clear * - h2; omega),
    fun hpos i hi => ?_⟩
  have hfull : d_int.sum = caps.sum := by dsimp only [d_00, d_end, d_start, rem, sr_int] at hpos; clear * - hpos hd_sum; omega
  have hdi_eq : d_int[i]'(hdil'.symm ▸ hi) = caps[i]'(hcapsl.symm ▸ hi) := by
    by_contra hne
    have hlt : d_int[i]'(hdil'.symm ▸ hi) < caps[i]'(hcapsl.symm ▸ hi) :=
      Nat.lt_of_le_of_ne (hd_le i (hcapsl.symm ▸ hi)) hne
    have hsum_lt : d_int.sum < caps.sum := by
      have h1 : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil'.symm ▸ k.isLt)) := by
        apply List.ext_getElem (by simp [hdil']); intro j hj _; simp
      have h2 : caps = List.ofFn (fun k : Fin (M - 1) => caps[k.val]'(hcapsl.symm ▸ k.isLt)) := by
        apply List.ext_getElem (by simp [hcapsl]); intro j hj _; simp
      have hs1 : d_int.sum = (List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil'.symm ▸ k.isLt))).sum := congrArg List.sum h1
      have hs2 : caps.sum = (List.ofFn (fun k : Fin (M - 1) => caps[k.val]'(hcapsl.symm ▸ k.isLt))).sum := congrArg List.sum h2
      rw [hs1, hs2, List.sum_ofFn, List.sum_ofFn]
      exact Finset.sum_lt_sum (fun k _ => hd_le k.val (hcapsl.symm ▸ k.isLt)) ⟨⟨i, hi⟩, Finset.mem_univ _, hlt⟩
    clear * - hfull hsum_lt; omega
  simp only [caps, List.getElem_ofFn] at hdi_eq
  simp only [eb_int, ec_int, List.getElem_ofFn]; clear * - hdi_eq; omega


private lemma s5_hub_swap_bc_both_eq {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : sr ≤ s5DcapAll b_cur c_in ∨
      (M = 3 ∧ sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg) ∧
        (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg)))
    (ub : Fin (M - 1))
    (hbu3 : 3 ≤ (b_cur[ub.val + 1]'(s5_succ_lt hblen ub.isLt)).deg)
    (hcu3 : 3 ≤ (c_in[ub.val + 1]'(s5_succ_lt hclen ub.isLt)).deg) :
    ∃ (b_sw c_sw : List S5Item) (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hbsw_l : b_sw.length = M) (hcsw_l : c_sw.length = M)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) ∧
      (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) ∧
      b_sw[0]'(s5_lt0 hbsw_l hM3) = b_cur[ub.val + 1]'(s5_succ_lt hblen ub.isLt) ∧
      c_sw[0]'(s5_lt0 hcsw_l hM3) = c_in[ub.val + 1]'(s5_succ_lt hclen ub.isLt) ∧
      b_sw[ub.val + 1]'(s5_succ_lt hbsw_l ub.isLt) = b_cur[0]'(s5_lt0 hblen hM3) ∧
      c_sw[ub.val + 1]'(s5_succ_lt hcsw_l ub.isLt) = c_in[0]'(s5_lt0 hclen hM3) ∧
      (ub ≠ ub → b_sw[ub.val + 1]'(s5_succ_lt hbsw_l ub.isLt) = b_cur[ub.val + 1]'(s5_succ_lt hblen ub.isLt) ∧
        c_sw[ub.val + 1]'(s5_succ_lt hcsw_l ub.isLt) = c_in[ub.val + 1]'(s5_succ_lt hclen ub.isLt)) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ ub.val + 1 → i ≠ ub.val + 1 →
        b_sw[i]'(hbsw_l.symm ▸ hi) = b_cur[i]'(hblen.symm ▸ hi) ∧
        c_sw[i]'(hcsw_l.symm ▸ hi) = c_in[i]'(hclen.symm ▸ hi)) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_sw[i + 1]'(s5_succ_lt hbsw_l hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_sw[i + 1]'(s5_succ_lt hcsw_l hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
  have hold_dcap : s5DcapAll b_cur c_in =
      min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
          ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3) +
      (List.ofFn (fun i : Fin (M - 1) =>
        min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
            ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))).sum := by
    have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by
      cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
    have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by
      cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
    simp only [s5DcapAll, hhd_b, hhd_c, s5DcapInt]
    congr 2; apply List.ext_getElem (by simp [hblen, hclen])
    intro i hi _; simp [List.getElem_tail]
  obtain ⟨b_sw, hb_sw_eq⟩ : ∃ x, x = b_cur.swap 0 (ub.val + 1) := ⟨_, rfl⟩
  have hbsw_l : b_sw.length = M := by rw [hb_sw_eq]; simp [hblen]
  have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) := by
    rw [hb_sw_eq]; exact Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
  have hbsw_0 : b_sw[0]'(by clear * - hM3 hbsw_l; omega) = b_cur[ub.val + 1]'(s5_lt_succ_len hblen ub.isLt) := by
    simp only [hb_sw_eq]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - ub hblen; omega)]
  have hbsw_ub : b_sw[ub.val + 1]'(by clear * - ub hbsw_l; omega) = b_cur[0]'(s5_lt0_len hblen hM3) := by
    simp only [hb_sw_eq]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - hM3 hblen; omega)]
  have hbsw_o : ∀ i (hi : i < M), i ≠ 0 → i ≠ ub.val + 1 →
      b_sw[i]'(by clear * - hi hbsw_l; omega) = b_cur[i]'(by clear * - hi hblen; omega) := fun i hi h0 hu => by
    simp only [hb_sw_eq]; exact List.getElem_swap_of_ne h0 hu _
  have hbsw_sum : (b_sw.map S5Item.deg).sum = (b_cur.map S5Item.deg).sum := by
    simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hbsw_ms
  obtain ⟨c_sw, hc_sw_eq⟩ : ∃ x, x = c_in.swap 0 (ub.val + 1) := ⟨_, rfl⟩
  have hcsw_l : c_sw.length = M := by rw [hc_sw_eq]; simp [hclen]
  have hcsw_ms : (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) := by
    rw [hc_sw_eq]; exact Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
  have hcsw_0 : c_sw[0]'(by clear * - hM3 hcsw_l; omega) = c_in[ub.val + 1]'(s5_lt_succ_len hclen ub.isLt) := by
    simp only [hc_sw_eq]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - ub hclen; omega)]
  have hcsw_ub : c_sw[ub.val + 1]'(by clear * - ub hcsw_l; omega) = c_in[0]'(s5_lt0_len hclen hM3) := by
    simp only [hc_sw_eq]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - hM3 hclen; omega)]
  have hcsw_o : ∀ i (hi : i < M), i ≠ 0 → i ≠ ub.val + 1 →
      c_sw[i]'(by clear * - hi hcsw_l; omega) = c_in[i]'(by clear * - hi hclen; omega) := fun i hi h0 hu => by
    simp only [hc_sw_eq]; exact List.getElem_swap_of_ne h0 hu _
  have hcsw_sum : (c_sw.map S5Item.deg).sum = (c_in.map S5Item.deg).sum := by
    simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hcsw_ms
  let caps := List.ofFn (fun i : Fin (M - 1) =>
    min ((b_sw[i.val + 1]'(by clear * - i hbsw_l; omega)).deg - 2)
        ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2))
  have hbuild_eq := fun js je s_cap e_cap z_cap hjsne hrem hs_b0 he_c0 hs_c he_b =>
    s5g_build_diag_alloc b_sw c_sw hM3 hbsw_l hcsw_l
      (fun it hit => hb2 it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) (by rw [hbsw_0]; exact hbu3)
      (fun it hit => hc2 it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit))) (by rw [hcsw_0]; exact hcu3)
      (by rw [hbsw_sum]; exact hsum1) (by rw [hbsw_sum, hcsw_sum]; exact hsum2)
      js je s_cap e_cap z_cap hjsne hrem hs_b0 he_c0 hs_c he_b
  rcases hsr with hall | ⟨hM3_eq, hsrb, hsrc, hb_dom, hc_dom⟩
  · have hcaps_sum : sr ≤ caps.sum + min ((b_sw[0]'(by clear * - hM3 hbsw_l; omega)).deg - 3)
        ((c_sw[0]'(by clear * - hM3 hcsw_l; omega)).deg - 3) := by
      have hdiff : caps.sum + min ((b_cur[ub.val + 1]'(s5_lt_succ_len hblen ub.isLt)).deg - 2)
          ((c_in[ub.val + 1]'(s5_lt_succ_len hclen ub.isLt)).deg - 2) =
          (List.ofFn (fun i : Fin (M - 1) =>
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))).sum +
          min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 2)
              ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 2) := by
        dsimp only [caps]; rw [List.sum_ofFn, List.sum_ofFn]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ub), ← Finset.add_sum_erase _ _ (Finset.mem_univ ub)]
        have hcongr : ∑ i ∈ Finset.univ.erase ub,
            min ((b_sw[i.val + 1]'(by clear * - i hbsw_l; omega)).deg - 2)
                ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2) =
            ∑ i ∈ Finset.univ.erase ub,
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2) :=
          Finset.sum_congr rfl (fun i hi => by
            have hne : i.val ≠ ub.val := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
            rw [hbsw_o (i.val + 1) (by clear * - i; omega) (by omega) (by clear * - hne; omega),
                hcsw_o (i.val + 1) (by clear * - i; omega) (by omega) (by clear * - hne; omega)])
        rw [hcongr, hbsw_ub, hcsw_ub]; clear * - ; omega
      rw [hbsw_0, hcsw_0]; clear * - hall hold_dcap hdiff hb0 hc0 hbu3 hcu3; omega
    rcases hbuild_eq ub ub 0 0 (min ((b_sw[0]'(by clear * - hM3 hbsw_l; omega)).deg - 3)
          ((c_sw[0]'(by clear * - hM3 hcsw_l; omega)).deg - 3))
        (fun h => by clear * - h; omega) (by clear * - hcaps_sum; omega)
        (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega) (by clear * - ; omega) with
      ⟨d_00, ds, de, d_int, ebi, eci, eb0, ec0, hdil', hebl, hecl, hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩
    exact ⟨b_sw, c_sw, d_00, ds, de, ub, ub, d_int, ebi, eci, eb0, ec0,
      hbsw_l, hcsw_l, hdil', hebl, hecl, hbsw_ms, hcsw_ms, hbsw_0, hcsw_0, hbsw_ub, hcsw_ub,
      fun h => (h rfl).elim, fun i hi h0 hu _ => ⟨hbsw_o i hi h0 hu, hcsw_o i hi h0 hu⟩,
      hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩
  · let vo : Fin (M - 1) := ⟨1 - ub.val, by clear * - hM3_eq ub; omega⟩
    have hvo_ne : vo ≠ ub := fun h => by have := congrArg Fin.val h; dsimp only [vo] at this; clear * - this hM3_eq ub; omega
    let A0 := (b_sw[0]'(by clear * - hM3 hbsw_l; omega)).deg - 3
    let A1 := (b_sw[ub.val + 1]'(by clear * - ub hbsw_l; omega)).deg - 2
    let A2 := (b_sw[vo.val + 1]'(by clear * - vo hbsw_l; omega)).deg - 2
    let B0 := (c_sw[0]'(by clear * - hM3 hcsw_l; omega)).deg - 3
    let B1 := (c_sw[ub.val + 1]'(by clear * - ub hcsw_l; omega)).deg - 2
    let B2 := (c_sw[vo.val + 1]'(by clear * - vo hcsw_l; omega)).deg - 2
    let m1 := min A1 B1; let m2 := min A2 B2
    let s1 := min A0 (B2 - m2); let e1 := min B0 (A1 - m1); let z1 := min (A0 - s1) (B0 - e1)
    let s2 := min A0 (B1 - m1); let e2 := min B0 (A2 - m2); let z2 := min (A0 - s2) (B0 - e2)
    have hcaps_eq : caps.sum = m1 + m2 := by
      dsimp only [caps]; rw [List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ ub)]
      have her : Finset.univ.erase ub = {vo} := by
        ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        constructor
        · intro hne; apply Fin.ext; dsimp only [vo]; have hnv : k.val ≠ ub.val := fun h => hne (Fin.ext h); clear * - hnv hM3_eq ub k; omega
        · rintro rfl; exact hvo_ne
      rw [her, Finset.sum_singleton]
    have hA_sum : 2 * sr ≤ A0 + A1 + A2 := by
      have hb_len3 : b_sw.length = 3 := by clear * - hbsw_l hM3_eq; omega
      rcases List.length_eq_three.mp hb_len3 with ⟨a0, a1, a2, hbeq⟩
      have hsm : (b_sw.map S5Item.deg).sum = a0.deg + a1.deg + a2.deg := by simp [hbeq]; omega
      have h2a1 : 2 ≤ a1.deg := hb2 a1 (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr (by simp [hbeq])))
      have h2a2 : 2 ≤ a2.deg := hb2 a2 (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr (by simp [hbeq])))
      have h0a0 : 3 ≤ a0.deg := by
        have := hbsw_0; simp only [hbeq, List.getElem_cons_zero] at this; rw [this]; exact hbu3
      dsimp only [A0, A1, A2]; rcases (by clear * - ub hM3_eq; omega : ub.val = 0 ∨ ub.val = 1) with hu0 | hu1
      · have hvo1 : vo.val = 1 := by dsimp only [vo]; clear * - hu0; omega
        simp only [hu0, hvo1, hbeq, List.getElem_cons_zero, List.getElem_cons_succ]; clear * - hsm hsum1 hbsw_sum hsrc hM3_eq h0a0 h2a1 h2a2; omega
      · have hvo0 : vo.val = 0 := by dsimp only [vo]; clear * - hu1; omega
        simp only [hu1, hvo0, hbeq, List.getElem_cons_zero, List.getElem_cons_succ]; clear * - hsm hsum1 hbsw_sum hsrc hM3_eq h0a0 h2a1 h2a2; omega
    have hB_sum : 2 * sr ≤ B0 + B1 + B2 := by
      have hc_len3 : c_sw.length = 3 := by clear * - hcsw_l hM3_eq; omega
      rcases List.length_eq_three.mp hc_len3 with ⟨a0, a1, a2, hceq⟩
      have hsm : (c_sw.map S5Item.deg).sum = a0.deg + a1.deg + a2.deg := by simp [hceq]; omega
      have h2a1 : 2 ≤ a1.deg := hc2 a1 (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr (by simp [hceq])))
      have h2a2 : 2 ≤ a2.deg := hc2 a2 (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr (by simp [hceq])))
      have h0a0 : 3 ≤ a0.deg := by
        have := hcsw_0; simp only [hceq, List.getElem_cons_zero] at this; rw [this]; exact hcu3
      dsimp only [B0, B1, B2]; rcases (by clear * - ub hM3_eq; omega : ub.val = 0 ∨ ub.val = 1) with hu0 | hu1
      · have hvo1 : vo.val = 1 := by dsimp only [vo]; clear * - hu0; omega
        simp only [hu0, hvo1, hceq, List.getElem_cons_zero, List.getElem_cons_succ]; clear * - hsm hsum1 hsum2 hcsw_sum hsrb hM3_eq h0a0 h2a1 h2a2; omega
      · have hvo0 : vo.val = 0 := by dsimp only [vo]; clear * - hu1; omega
        simp only [hu1, hvo0, hceq, List.getElem_cons_zero, List.getElem_cons_succ]; clear * - hsm hsum1 hsum2 hcsw_sum hsrb hM3_eq h0a0 h2a1 h2a2; omega
    have hA1_dom : A0 + 1 ≤ A1 ∧ A2 ≤ A1 := by
      dsimp only [A0, A1, A2]; rw [hbsw_0, hbsw_ub]
      have h1 := hb_dom _ (List.getElem_mem (n := ub.val + 1) (by clear * - ub hblen; omega))
      have h2 := hb_dom _ (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr (List.getElem_mem (l := b_sw) (n := vo.val + 1) (by clear * - vo hbsw_l; omega))))
      clear * - h1 h2 hbu3 hb0; omega
    have hB1_dom : B0 + 1 ≤ B1 ∧ B2 ≤ B1 := by
      dsimp only [B0, B1, B2]; rw [hcsw_0, hcsw_ub]
      have h1 := hc_dom _ (List.getElem_mem (n := ub.val + 1) (by clear * - ub hclen; omega))
      have h2 := hc_dom _ (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr (List.getElem_mem (l := c_sw) (n := vo.val + 1) (by clear * - vo hcsw_l; omega))))
      clear * - h1 h2 hcu3 hc0; omega
    have hm3_cap : sr ≤ m1 + m2 + max (s1 + e1 + z1) (s2 + e2 + z2) :=
      s5g_m3_cap hA_sum hB_sum hA1_dom hB1_dom
    have hs1_le : s1 ≤ B2 - m2 := Nat.min_le_right _ _
    have he1_le : e1 ≤ A1 - m1 := Nat.min_le_right _ _
    have hs2_le : s2 ≤ B1 - m1 := Nat.min_le_right _ _
    have he2_le : e2 ≤ A2 - m2 := Nat.min_le_right _ _
    have hs1z1 : s1 + z1 ≤ A0 := by dsimp only [s1, z1]; omega
    have he1z1 : e1 + z1 ≤ B0 := by dsimp only [e1, z1]; omega
    have hs2z2 : s2 + z2 ≤ A0 := by dsimp only [s2, z2]; omega
    have he2z2 : e2 + z2 ≤ B0 := by dsimp only [e2, z2]; omega
    by_cases hp1 : s2 + e2 + z2 ≤ s1 + e1 + z1
    · have hrem1 : sr ≤ caps.sum + s1 + e1 + z1 := by
        rw [hcaps_eq, add_assoc (m1 + m2) s1, add_assoc (m1 + m2) (s1 + e1)]
        exact le_trans hm3_cap (Nat.add_le_add_left (max_le le_rfl hp1) _)
      rcases hbuild_eq vo ub s1 e1 z1 (fun _ _ => hvo_ne) hrem1
          hs1z1 he1z1 hs1_le he1_le with
        ⟨d_00, ds, de, d_int, ebi, eci, eb0, ec0, hdil', hebl, hecl, hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩
      exact ⟨b_sw, c_sw, d_00, ds, de, vo, ub, d_int, ebi, eci, eb0, ec0,
        hbsw_l, hcsw_l, hdil', hebl, hecl, hbsw_ms, hcsw_ms, hbsw_0, hcsw_0, hbsw_ub, hcsw_ub,
        fun h => (h rfl).elim, fun i hi h0 hu _ => ⟨hbsw_o i hi h0 hu, hcsw_o i hi h0 hu⟩,
        hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩
    · have hrem2 : sr ≤ caps.sum + s2 + e2 + z2 := by
        rw [hcaps_eq, add_assoc (m1 + m2) s2, add_assoc (m1 + m2) (s2 + e2)]
        exact le_trans hm3_cap (Nat.add_le_add_left (max_le (Nat.le_of_not_le hp1) le_rfl) _)
      rcases hbuild_eq ub vo s2 e2 z2 (fun _ _ => hvo_ne.symm) hrem2
          hs2z2 he2z2 hs2_le he2_le with
        ⟨d_00, ds, de, d_int, ebi, eci, eb0, ec0, hdil', hebl, hecl, hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩
      exact ⟨b_sw, c_sw, d_00, ds, de, ub, vo, d_int, ebi, eci, eb0, ec0,
        hbsw_l, hcsw_l, hdil', hebl, hecl, hbsw_ms, hcsw_ms, hbsw_0, hcsw_0, hbsw_ub, hcsw_ub,
        fun h => (h rfl).elim, fun i hi h0 hu _ => ⟨hbsw_o i hi h0 hu, hcsw_o i hi h0 hu⟩,
        hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩


private lemma s5_hub_swap_bc_both {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : sr ≤ s5DcapAll b_cur c_in ∨
      (M = 3 ∧ sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg) ∧
        (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg)))
    (ub uc : Fin (M - 1))
    (hbu3 : 3 ≤ (b_cur[ub.val + 1]'(s5_succ_lt hblen ub.isLt)).deg)
    (hcu3 : 3 ≤ (c_in[uc.val + 1]'(s5_succ_lt hclen uc.isLt)).deg) :
    ∃ (b_sw c_sw : List S5Item) (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hbsw_l : b_sw.length = M) (hcsw_l : c_sw.length = M)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) ∧
      (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) ∧
      b_sw[0]'(s5_lt0 hbsw_l hM3) = b_cur[ub.val + 1]'(s5_succ_lt hblen ub.isLt) ∧
      c_sw[0]'(s5_lt0 hcsw_l hM3) = c_in[uc.val + 1]'(s5_succ_lt hclen uc.isLt) ∧
      b_sw[ub.val + 1]'(s5_succ_lt hbsw_l ub.isLt) = b_cur[0]'(s5_lt0 hblen hM3) ∧
      c_sw[ub.val + 1]'(s5_succ_lt hcsw_l ub.isLt) = c_in[0]'(s5_lt0 hclen hM3) ∧
      (ub ≠ uc → b_sw[uc.val + 1]'(s5_succ_lt hbsw_l uc.isLt) = b_cur[uc.val + 1]'(s5_succ_lt hblen uc.isLt) ∧
        c_sw[uc.val + 1]'(s5_succ_lt hcsw_l uc.isLt) = c_in[ub.val + 1]'(s5_succ_lt hclen ub.isLt)) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ ub.val + 1 → i ≠ uc.val + 1 →
        b_sw[i]'(hbsw_l.symm ▸ hi) = b_cur[i]'(hblen.symm ▸ hi) ∧
        c_sw[i]'(hcsw_l.symm ▸ hi) = c_in[i]'(hclen.symm ▸ hi)) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_sw[0]'(s5_lt0 hbsw_l hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_sw[0]'(s5_lt0 hcsw_l hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_sw[i + 1]'(s5_succ_lt hbsw_l hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_sw[i + 1]'(s5_succ_lt hcsw_l hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
  have hold_dcap : s5DcapAll b_cur c_in =
      min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
          ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3) +
      (List.ofFn (fun i : Fin (M - 1) =>
        min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
            ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))).sum := by
    have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by
      cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
    have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by
      cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
    simp only [s5DcapAll, hhd_b, hhd_c, s5DcapInt]
    congr 2; apply List.ext_getElem (by simp [hblen, hclen])
    intro i hi _; simp [List.getElem_tail]
  by_cases heq_u : ub = uc
  · subst heq_u
    exact s5_hub_swap_bc_both_eq b_cur c_in hM3 hblen hclen hb2 hb0 hc2 hc0 hsum1 hsum2 hsr ub hbu3 hcu3
  · have hne_val : ub.val ≠ uc.val := fun h => heq_u (Fin.ext h)
    obtain ⟨b_sw, hb_sw_eq⟩ : ∃ x, x = b_cur.swap 0 (ub.val + 1) := ⟨_, rfl⟩
    have hbsw_l : b_sw.length = M := by rw [hb_sw_eq]; simp [hblen]
    have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) := by
      rw [hb_sw_eq]; exact Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
    have hbsw_0 : b_sw[0]'(by clear * - hM3 hbsw_l; omega) = b_cur[ub.val + 1]'(s5_lt_succ_len hblen ub.isLt) := by
      simp only [hb_sw_eq]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - ub hblen; omega)]
    have hbsw_ub : b_sw[ub.val + 1]'(by clear * - ub hbsw_l; omega) = b_cur[0]'(s5_lt0_len hblen hM3) := by
      simp only [hb_sw_eq]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - hM3 hblen; omega)]
    have hbsw_o : ∀ i (hi : i < M), i ≠ 0 → i ≠ ub.val + 1 →
        b_sw[i]'(by clear * - hi hbsw_l; omega) = b_cur[i]'(by clear * - hi hblen; omega) := fun i hi h0 hu => by
      simp only [hb_sw_eq]; exact List.getElem_swap_of_ne h0 hu _
    have hbsw_sum : (b_sw.map S5Item.deg).sum = (b_cur.map S5Item.deg).sum := by
      simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hbsw_ms
    let c1_sw := c_in.swap 0 (uc.val + 1)
    obtain ⟨c_sw, hc_sw_eq⟩ : ∃ x, x = c1_sw.swap (ub.val + 1) (uc.val + 1) := ⟨_, rfl⟩
    have hc1_l : c1_sw.length = M := by simp [c1_sw, hclen]
    have hcsw_l : c_sw.length = M := by rw [hc_sw_eq]; simp [hc1_l]
    have hcsw_ms : (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) := by
      rw [hc_sw_eq]; exact (Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)).trans (Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _))
    have hcsw_0 : c_sw[0]'(by clear * - hM3 hcsw_l; omega) = c_in[uc.val + 1]'(s5_lt_succ_len hclen uc.isLt) := by
      simp only [hc_sw_eq]
      rw [List.getElem_swap_of_ne (by omega) (by omega) _]
      dsimp only [c1_sw]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - uc hclen; omega)]
    have hcsw_ub : c_sw[ub.val + 1]'(by clear * - ub hcsw_l; omega) = c_in[0]'(s5_lt0_len hclen hM3) := by
      simp only [hc_sw_eq]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - uc hc1_l; omega)]
      dsimp only [c1_sw]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - hM3 hclen; omega)]
    have hcsw_uc : c_sw[uc.val + 1]'(by clear * - uc hcsw_l; omega) = c_in[ub.val + 1]'(s5_lt_succ_len hclen ub.isLt) := by
      simp only [hc_sw_eq]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - ub hc1_l; omega)]
      exact List.getElem_swap_of_ne (by omega) (by clear * - hne_val; omega) _
    have hcsw_o : ∀ i (hi : i < M), i ≠ 0 → i ≠ ub.val + 1 → i ≠ uc.val + 1 →
        c_sw[i]'(by clear * - hi hcsw_l; omega) = c_in[i]'(by clear * - hi hclen; omega) := fun i hi h0 hub huc => by
      simp only [hc_sw_eq]
      rw [List.getElem_swap_of_ne hub huc _]
      exact List.getElem_swap_of_ne h0 huc _
    have hcsw_sum : (c_sw.map S5Item.deg).sum = (c_in.map S5Item.deg).sum := by
      simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hcsw_ms
    let x0 := (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 2
    let y0 := (c_in[0]'(s5_lt0_len hclen hM3)).deg - 2
    let x1 := (b_cur[ub.val + 1]'(s5_lt_succ_len hblen ub.isLt)).deg - 2
    let y1 := (c_in[ub.val + 1]'(s5_lt_succ_len hclen ub.isLt)).deg - 2
    let x2 := (b_cur[uc.val + 1]'(s5_lt_succ_len hblen uc.isLt)).deg - 2
    let y2 := (c_in[uc.val + 1]'(s5_lt_succ_len hclen uc.isLt)).deg - 2
    let m0 := min x0 y0; let m2 := min x2 y1
    let s1 := min (x1 - 1) (y1 - m2); let e1 := min (y2 - 1) (x0 - m0); let z1 := min (x1 - 1 - s1) (y2 - 1 - e1)
    let s2 := min (x1 - 1) (y0 - m0); let e2 := min (y2 - 1) (x2 - m2); let z2 := min (x1 - 1 - s2) (y2 - 1 - e2)
    have hflow3 : (min x0 y0 - 1) + min x1 y1 + min x2 y2 ≤ m0 + m2 + max (s1 + e1 + z1) (s2 + e2 + z2) :=
      s5g_flow3 (by dsimp only [x0]; clear * - hb0; omega) (by dsimp only [y0]; clear * - hc0; omega)
        (by dsimp only [x1]; clear * - hbu3; omega) (by dsimp only [y2]; clear * - hcu3; omega)
    let caps := List.ofFn (fun i : Fin (M - 1) =>
      min ((b_sw[i.val + 1]'(by clear * - i hbsw_l; omega)).deg - 2)
          ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2))
    have hcaps_diff : caps.sum + min x1 y1 + min x2 y2 =
        (List.ofFn (fun i : Fin (M - 1) =>
          min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
              ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))).sum + m0 + m2 := by
      dsimp only [caps]; rw [List.sum_ofFn, List.sum_ofFn]
      have hmem_uc : uc ∈ Finset.univ.erase ub := Finset.mem_erase.mpr ⟨Ne.symm heq_u, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ub), ← Finset.add_sum_erase _ _ hmem_uc]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ub), ← Finset.add_sum_erase _ _ hmem_uc]
      have hcongr : ∑ i ∈ (Finset.univ.erase ub).erase uc,
          min ((b_sw[i.val + 1]'(by clear * - i hbsw_l; omega)).deg - 2)
              ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2) =
          ∑ i ∈ (Finset.univ.erase ub).erase uc,
          min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
              ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2) :=
        Finset.sum_congr rfl (fun i hi => by
          have hne_c : i.val ≠ uc.val := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hne_b : i.val ≠ ub.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Fin.ext h)
          rw [hbsw_o (i.val + 1) (by clear * - i; omega) (by omega) (by clear * - hne_b; omega),
              hcsw_o (i.val + 1) (by clear * - i; omega) (by omega) (by clear * - hne_b; omega) (by clear * - hne_c; omega)])
      rw [hcongr, hbsw_ub, hcsw_ub, hbsw_o (uc.val + 1) (by clear * - uc; omega) (by omega) (by clear * - hne_val; omega), hcsw_uc]
      dsimp only [m0, m2, x0, y0, x1, y1, x2, y2]; clear * - ; omega
    have hcaps_tot : sr ≤ caps.sum + max (s1 + e1 + z1) (s2 + e2 + z2) := by
      rcases hsr with hall | ⟨hM3_eq, hsrb, hsrc, hb_dom, hc_dom⟩
      · have hm_eq : min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
            ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3) = min x0 y0 - 1 := by
          dsimp only [x0, y0]; clear * - hb0 hc0; omega
        rw [hold_dcap, hm_eq] at hall; clear * - hall hflow3 hcaps_diff; omega
      · have hcaps_eq : caps.sum = m0 + m2 := by
          dsimp only [caps]; rw [List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ ub)]
          have her : Finset.univ.erase ub = {uc} := by
            ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
            constructor
            · intro hne; apply Fin.ext; have hnv : k.val ≠ ub.val := fun h => hne (Fin.ext h); clear * - hnv hne_val hM3_eq ub uc k; omega
            · rintro rfl; exact Ne.symm heq_u
          rw [her, Finset.sum_singleton, hbsw_ub, hcsw_ub,
              hbsw_o (uc.val + 1) (by clear * - uc; omega) (by omega) (by clear * - hne_val; omega), hcsw_uc]
        have hA_sum : 2 * sr ≤ (x1 - 1) + x0 + x2 := by
          have h3 : b_cur.length = 3 := by clear * - hblen hM3_eq; omega
          rcases List.length_eq_three.mp h3 with ⟨a0, a1, a2, hbeq⟩
          have hsm : (b_cur.map S5Item.deg).sum = a0.deg + a1.deg + a2.deg := by simp [hbeq]; omega
          have h2a1 : 2 ≤ a1.deg := hb2 a1 (by simp [hbeq])
          have h2a2 : 2 ≤ a2.deg := hb2 a2 (by simp [hbeq])
          have h0a0 : 3 ≤ a0.deg := by simpa [hbeq] using hb0
          dsimp only [x0, x1, x2]
          rcases (by clear * - ub hM3_eq; omega : ub.val = 0 ∨ ub.val = 1) with hu0 | hu1
          · have huc1 : uc.val = 1 := by clear * - hu0 hne_val uc hM3_eq; omega
            simp only [hu0, huc1, hbeq, List.getElem_cons_zero, List.getElem_cons_succ] at hbu3 ⊢
            clear * - hsm hsum1 hsrc hM3_eq h0a0 h2a1 h2a2 hbu3; omega
          · have huc0 : uc.val = 0 := by clear * - hu1 hne_val uc hM3_eq; omega
            simp only [hu1, huc0, hbeq, List.getElem_cons_zero, List.getElem_cons_succ] at hbu3 ⊢
            clear * - hsm hsum1 hsrc hM3_eq h0a0 h2a1 h2a2 hbu3; omega
        have hB_sum : 2 * sr ≤ (y2 - 1) + y0 + y1 := by
          have h3 : c_in.length = 3 := by clear * - hclen hM3_eq; omega
          rcases List.length_eq_three.mp h3 with ⟨a0, a1, a2, hceq⟩
          have hsm : (c_in.map S5Item.deg).sum = a0.deg + a1.deg + a2.deg := by simp [hceq]; omega
          have h2a1 : 2 ≤ a1.deg := hc2 a1 (by simp [hceq])
          have h2a2 : 2 ≤ a2.deg := hc2 a2 (by simp [hceq])
          have h0a0 : 3 ≤ a0.deg := by simpa [hceq] using hc0
          dsimp only [y0, y1, y2]
          rcases (by clear * - ub hM3_eq; omega : ub.val = 0 ∨ ub.val = 1) with hu0 | hu1
          · have huc1 : uc.val = 1 := by clear * - hu0 hne_val uc hM3_eq; omega
            simp only [hu0, huc1, hceq, List.getElem_cons_zero, List.getElem_cons_succ] at hcu3 ⊢
            clear * - hsm hsum1 hsum2 hsrb hM3_eq h0a0 h2a1 h2a2 hcu3; omega
          · have huc0 : uc.val = 0 := by clear * - hu1 hne_val uc hM3_eq; omega
            simp only [hu1, huc0, hceq, List.getElem_cons_zero, List.getElem_cons_succ] at hcu3 ⊢
            clear * - hsm hsum1 hsum2 hsrb hM3_eq h0a0 h2a1 h2a2 hcu3; omega
        have hx_dom : x1 ≤ x0 ∧ x2 ≤ x0 ∧ 1 ≤ x1 := by
          dsimp only [x0, x1, x2]
          have h1 := hb_dom _ (List.getElem_mem (n := ub.val + 1) (by clear * - ub hblen; omega))
          have h2 := hb_dom _ (List.getElem_mem (n := uc.val + 1) (by clear * - uc hblen; omega))
          clear * - h1 h2 hbu3; omega
        have hy_dom : y1 ≤ y0 ∧ y2 ≤ y0 ∧ 1 ≤ y2 := by
          dsimp only [y0, y1, y2]
          have h1 := hc_dom _ (List.getElem_mem (n := ub.val + 1) (by clear * - ub hclen; omega))
          have h2 := hc_dom _ (List.getElem_mem (n := uc.val + 1) (by clear * - uc hclen; omega))
          clear * - h1 h2 hcu3; omega
        rw [hcaps_eq]
        exact s5g_m3_cap hA_sum hB_sum ⟨by clear * - hx_dom; omega, hx_dom.2.1⟩ ⟨by clear * - hy_dom; omega, hy_dom.1⟩
    have hbuild := fun js je s_cap e_cap z_cap hjsne hrem (hs_x1 : s_cap + z_cap ≤ x1 - 1) (he_y2 : e_cap + z_cap ≤ y2 - 1) hs_c he_b =>
        s5g_build_diag_alloc b_sw c_sw hM3 hbsw_l hcsw_l
          (fun it hit => hb2 it (Multiset.mem_coe.mp (hbsw_ms ▸ Multiset.mem_coe.mpr hit))) (by rw [hbsw_0]; exact hbu3)
          (fun it hit => hc2 it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit))) (by rw [hcsw_0]; exact hcu3)
          (by rw [hbsw_sum]; exact hsum1) (by rw [hbsw_sum, hcsw_sum]; exact hsum2)
          js je s_cap e_cap z_cap (fun _ _ => hjsne) hrem
          (by rw [hbsw_0]; dsimp only [x1] at hs_x1; clear * - hs_x1; omega)
          (by rw [hcsw_0]; dsimp only [y2] at he_y2; clear * - he_y2; omega) hs_c he_b
    have hs1_le : s1 ≤ y1 - m2 := Nat.min_le_right _ _
    have he1_le : e1 ≤ x0 - m0 := Nat.min_le_right _ _
    have hs2_le : s2 ≤ y0 - m0 := Nat.min_le_right _ _
    have he2_le : e2 ≤ x2 - m2 := Nat.min_le_right _ _
    have hs1z1 : s1 + z1 ≤ x1 - 1 := by dsimp only [s1, z1]; omega
    have he1z1 : e1 + z1 ≤ y2 - 1 := by dsimp only [e1, z1]; omega
    have hs2z2 : s2 + z2 ≤ x1 - 1 := by dsimp only [s2, z2]; omega
    have he2z2 : e2 + z2 ≤ y2 - 1 := by dsimp only [e2, z2]; omega
    have huc_b := hbsw_o (uc.val + 1) (by clear * - uc; omega) (by omega) (by clear * - hne_val; omega)
    by_cases hp1 : s2 + e2 + z2 ≤ s1 + e1 + z1
    · have hrem1 : sr ≤ caps.sum + s1 + e1 + z1 := by
        rw [add_assoc caps.sum s1, add_assoc caps.sum (s1 + e1)]
        exact le_trans hcaps_tot (Nat.add_le_add_left (max_le le_rfl hp1) _)
      rcases hbuild uc ub s1 e1 z1 (Ne.symm heq_u) hrem1
          hs1z1 he1z1 (by rw [huc_b, hcsw_uc]; exact hs1_le) (by rw [hbsw_ub, hcsw_ub]; exact he1_le) with
        ⟨d_00, ds, de, d_int, ebi, eci, eb0, ec0, hdil', hebl, hecl, hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩
      exact ⟨b_sw, c_sw, d_00, ds, de, uc, ub, d_int, ebi, eci, eb0, ec0,
        hbsw_l, hcsw_l, hdil', hebl, hecl, hbsw_ms, hcsw_ms, hbsw_0, hcsw_0, hbsw_ub, hcsw_ub,
        fun _ => ⟨huc_b, hcsw_uc⟩,
        fun i hi h0 hub huc => ⟨hbsw_o i hi h0 hub, hcsw_o i hi h0 hub huc⟩,
        hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩
    · have hrem2 : sr ≤ caps.sum + s2 + e2 + z2 := by
        rw [add_assoc caps.sum s2, add_assoc caps.sum (s2 + e2)]
        exact le_trans hcaps_tot (Nat.add_le_add_left (max_le (Nat.le_of_not_le hp1) le_rfl) _)
      rcases hbuild ub uc s2 e2 z2 heq_u hrem2
          hs2z2 he2z2 (by rw [hbsw_ub, hcsw_ub]; exact hs2_le) (by rw [huc_b, hcsw_uc]; exact he2_le) with
        ⟨d_00, ds, de, d_int, ebi, eci, eb0, ec0, hdil', hebl, hecl, hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩
      exact ⟨b_sw, c_sw, d_00, ds, de, ub, uc, d_int, ebi, eci, eb0, ec0,
        hbsw_l, hcsw_l, hdil', hebl, hecl, hbsw_ms, hcsw_ms, hbsw_0, hcsw_0, hbsw_ub, hcsw_ub,
        fun _ => ⟨hbsw_o (uc.val + 1) (by clear * - uc; omega) (by omega) (by clear * - hne_val; omega), hcsw_uc⟩,
        fun i hi h0 hub huc => ⟨hbsw_o i hi h0 hub, hcsw_o i hi h0 hub huc⟩,
        hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩



private lemma s5_hub_swap_c_xor {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (b_cur[1]'(s5g_lt1 hblen hM3)).deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg ∧
        (b_cur[2]'(s5g_lt2_ge3 hblen hM3)).deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg))
    (u : Fin (M - 1)) (hcu3 : 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg) :
    let c_sw := c_in.swap 0 (u.val + 1)
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      c_sw.length = M ∧ (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) ∧
      c_sw[0]'(by simp [c_sw, hclen]; omega) = c_in[u.val + 1]'(s5_succ_lt hclen u.isLt) ∧
      c_sw[u.val + 1]'(by simp [c_sw, hclen]; omega) = c_in[0]'(s5_lt0 hclen hM3) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 → c_sw[i]'(by simp [c_sw, hclen]; omega) = c_in[i]'(hclen.symm ▸ hi)) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_cur[0]'(s5_lt0 hblen hM3)).deg ∧
      3 + d_00 + d_end + ec0 = (c_sw[0]'(by simp [c_sw, hclen]; omega)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_sw[i + 1]'(by simp [c_sw, hclen]; omega)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
  intro c_sw
  have hcsw_l : c_sw.length = M := by simp [c_sw, hclen]
  have hcsw_ms : (c_sw : Multiset S5Item) = (c_in : Multiset S5Item) :=
    Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
  have hcsw_0 : c_sw[0]'(by clear * - hM3 hcsw_l; omega) = c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt) := by
    dsimp only [c_sw]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - u hclen; omega)]
  have hcsw_u : c_sw[u.val + 1]'(by clear * - u hcsw_l; omega) = c_in[0]'(s5_lt0_len hclen hM3) := by
    dsimp only [c_sw]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - hM3 hclen; omega)]
  have hcsw_o : ∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 →
      c_sw[i]'(by clear * - hi hcsw_l; omega) = c_in[i]'(by clear * - hi hclen; omega) := fun i hi h0 hu =>
    List.getElem_swap_of_ne h0 hu _
  have hcsw_sum : (c_sw.map S5Item.deg).sum = (c_in.map S5Item.deg).sum := by
    simpa using congrArg (fun m : Multiset S5Item => (m.map S5Item.deg).sum) hcsw_ms
  by_cases hM3_eq : M = 3
  · subst hM3_eq
    rcases hsr.2 rfl with ⟨hsrb, hsrc, hb10, hb20⟩
    rcases s5_diag_M3_hub_swap b_cur c_sw hblen hcsw_l hb2 hb0
        (fun it hit => hc2 it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit)))
        (by rw [hcsw_0]; exact hcu3) hsum1 (by rw [hcsw_sum]; exact hsum2) hsrb hsrc (Or.inr ⟨hb10, hb20⟩) with
      ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
    exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
      hcsw_l, hcsw_ms, hcsw_0, hcsw_u, hcsw_o, hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor⟩
  · have hall : sr ≤ s5DcapAll b_cur c_in := hsr.1.resolve_right hM3_eq
    let A := (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg - 3
    let B := (b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3
    let C := (c_in[0]'(s5_lt0_len hclen hM3)).deg - 2
    let D := (b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg - 2
    let x1 := min A B; let x3 := min C D; let x2 := min (B - x1) (C - x3); let y2 := min (A - x1) (D - x3)
    have hflow : min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
        ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3) +
        min ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg - 2)
        ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg - 2) ≤ x1 + x2 + y2 + x3 :=
      s5g_flow_c hcu3 hb0 hc0 (hb2 _ (List.getElem_mem _))
    let caps := List.ofFn (fun i : Fin (M - 1) =>
      min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
          ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2))
    have hcaps_sum : sr ≤ caps.sum + x2 + y2 + x1 := by
      have hold : s5DcapAll b_cur c_in =
          min ((b_cur[0]'(s5_lt0_len hblen hM3)).deg - 3)
              ((c_in[0]'(s5_lt0_len hclen hM3)).deg - 3) +
          (List.ofFn (fun i : Fin (M - 1) =>
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))).sum := by
        have hhd_b : b_cur.headD ⟨3, []⟩ = b_cur[0]'(s5_lt0_len hblen hM3) := by
          cases b_cur with | nil => simp at hblen; omega | cons _ _ => rfl
        have hhd_c : c_in.headD ⟨3, []⟩ = c_in[0]'(s5_lt0_len hclen hM3) := by
          cases c_in with | nil => simp at hclen; omega | cons _ _ => rfl
        simp only [s5DcapAll, hhd_b, hhd_c, s5DcapInt]
        congr 2; apply List.ext_getElem (by simp [hblen, hclen])
        intro i hi _; simp [List.getElem_tail]
      have hdiff : caps.sum + min ((b_cur[u.val + 1]'(s5_lt_succ_len hblen u.isLt)).deg - 2)
          ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).deg - 2) =
          (List.ofFn (fun i : Fin (M - 1) =>
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2))).sum + x3 := by
        dsimp only [caps]; rw [List.sum_ofFn, List.sum_ofFn]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        have hcongr : ∑ i ∈ Finset.univ.erase u,
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_sw[i.val + 1]'(by clear * - i hcsw_l; omega)).deg - 2) =
            ∑ i ∈ Finset.univ.erase u,
            min ((b_cur[i.val + 1]'(s5_lt_succ_len hblen i.isLt)).deg - 2)
                ((c_in[i.val + 1]'(s5_lt_succ_len hclen i.isLt)).deg - 2) :=
          Finset.sum_congr rfl (fun i hi => by
            have hne : i.val ≠ u.val := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
            rw [hcsw_o (i.val + 1) (by clear * - i; omega) (by omega) (by clear * - hne; omega)])
        rw [hcongr, hcsw_u]; dsimp only [x3, C, D]; omega
      rw [hold] at hall; clear * - hall hflow hdiff; omega
    rcases s5g_build_diag_alloc b_cur c_sw hM3 hblen hcsw_l hb2 hb0
        (fun it hit => hc2 it (Multiset.mem_coe.mp (hcsw_ms ▸ Multiset.mem_coe.mpr hit))) (by rw [hcsw_0]; exact hcu3)
        hsum1 (by rw [hcsw_sum]; exact hsum2) u u x2 y2 x1
        (fun hx2 hy2 => by dsimp only [x2, y2, x3] at hx2 hy2; clear * - hx2 hy2; omega)
        (by dsimp only [caps] at hcaps_sum; exact hcaps_sum)
        (by dsimp only [x1, x2, B]; clear * - ; omega)
        (by rw [hcsw_0]; dsimp only [x1, y2, A]; clear * - ; omega)
        (by rw [hcsw_u]; dsimp only [x2, x3, C, D]; clear * - ; omega)
        (by rw [hcsw_u]; dsimp only [y2, x3, C, D]; clear * - ; omega) with
      ⟨d_00, d_start, d_end, d_int, eb_int, ec_int, eb0, ec0, hdil', hebl', hecl',
       hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩
    exact ⟨d_00, d_start, d_end, u, u, d_int, eb_int, ec_int, eb0, ec0,
      hdil', hebl', hecl', hcsw_l, hcsw_ms, hcsw_0, hcsw_u, hcsw_o,
      hdt, h0b, h0c, hpt, hebt, hect, hne, hxor⟩


private lemma s5_hub_swap_b_xor {M sr b₁ c₁ : ℕ} (b_cur c_in : List S5Item)
    (hM3 : 3 ≤ M) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb2 : ∀ it ∈ b_cur, 2 ≤ it.deg) (hb0 : 3 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg)
    (hc2 : ∀ it ∈ c_in, 2 ≤ it.deg) (hc0 : 3 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg)
    (hsum1 : (b_cur.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hsum2 : (b_cur.map S5Item.deg).sum + b₁ = (c_in.map S5Item.deg).sum + c₁)
    (hsr : (sr ≤ s5DcapAll b_cur c_in ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧
        (c_in[1]'(s5g_lt1 hclen hM3)).deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg ∧
        (c_in[2]'(s5g_lt2_ge3 hclen hM3)).deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg))
    (u : Fin (M - 1)) (hbu3 : 3 ≤ (b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).deg) :
    let b_sw := b_cur.swap 0 (u.val + 1)
    ∃ (d_00 d_start d_end : ℕ) (js je : Fin (M - 1))
      (d_int eb_int ec_int : List ℕ) (eb0 ec0 : ℕ)
      (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1),
      b_sw.length = M ∧ (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) ∧
      b_sw[0]'(by simp [b_sw, hblen]; omega) = b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt) ∧
      b_sw[u.val + 1]'(by simp [b_sw, hblen]; omega) = b_cur[0]'(s5_lt0 hblen hM3) ∧
      (∀ i (hi : i < M), i ≠ 0 → i ≠ u.val + 1 → b_sw[i]'(by simp [b_sw, hblen]; omega) = b_cur[i]'(hblen.symm ▸ hi)) ∧
      d_00 + d_start + d_end + d_int.sum = sr ∧
      3 + d_00 + d_start + eb0 = (b_sw[0]'(by simp [b_sw, hblen]; omega)).deg ∧
      3 + d_00 + d_end + ec0 = (c_in[0]'(s5_lt0 hclen hM3)).deg ∧
      (∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = je.val then d_end else 0) + eb_int[i]'(hebl.symm ▸ hi) =
          (b_sw[i + 1]'(by simp [b_sw, hblen]; omega)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + (if i = js.val then d_start else 0) + ec_int[i]'(hecl.symm ▸ hi) =
          (c_in[i + 1]'(s5_succ_lt hclen hi)).deg) ∧
      eb0 + eb_int.sum = c₁ ∧ ec0 + ec_int.sum = b₁ ∧
      (0 < d_start → 0 < d_end → js ≠ je) ∧
      (0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
        eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0) := by
  have hsr_sym : (sr ≤ s5DcapAll c_in b_cur ∨ M = 3) ∧
      (M = 3 → sr ≤ c₁ ∧ sr ≤ b₁ ∧
        (c_in[1]'(s5_lt1_len hclen hM3)).deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg ∧
        (c_in[2]'(by clear * - hM3 hclen; omega)).deg ≤ (c_in[0]'(s5_lt0_len hclen hM3)).deg) := by
    refine ⟨?_, fun h3 => by rcases hsr.2 h3 with ⟨a, b, c, d⟩; exact ⟨b, a, c, d⟩⟩
    rcases hsr.1 with hall | h3
    · left
      have h1 := s5DcapAll_add_one_eq b_cur c_in (by clear * - hM3; omega) hblen hclen hb0 hc0
      have h2 := s5DcapAll_add_one_eq c_in b_cur (by clear * - hM3; omega) hclen hblen hc0 hb0
      have hzip_sym : ∀ (U V : List ℕ), U.length = V.length →
          ((U.zip V).map (fun p => min p.1 p.2)).sum = ((V.zip U).map (fun p => min p.1 p.2)).sum := by
        intro U; induction U with
        | nil => intro V h; cases V with | nil => simp | cons _ _ => simp at h
        | cons a r ih => intro V h; cases V with | nil => simp at h | cons b s =>
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih s (by simpa using h)]; omega
      have hz := hzip_sym (b_cur.map (fun it => it.deg - 2)) (c_in.map (fun it => it.deg - 2)) (by simp [hblen, hclen])
      clear * - h1 h2 hz hall; omega
    · exact Or.inr h3
  rcases s5_hub_swap_c_xor (b₁ := c₁) (c₁ := b₁) c_in b_cur hM3 hclen hblen hc2 hc0 hb2 hb0
      (by clear * - hsum1 hsum2; omega) (by clear * - hsum2; omega) hsr_sym u hbu3 with
    ⟨d00, de, ds, je, js, di, eci, ebi, ec0, eb0, hdil, hecl, hebl,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  exact ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
    h1, h2, h3, h4, h5, by clear * - h6; omega, h8, h7, fun i hi => ⟨(h9 i hi).2, (h9 i hi).1⟩,
    h11, h10, fun a b => (h12 b a).symm, fun hp i hi => (h13 (by clear * - hp; omega) i hi).symm⟩


private def s5ItemO (it : S5Item) : ℕ :=
  ((it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum


private lemma s5Item_dF_eq_u1_add_O (it : S5Item) (h1 : ∀ op ∈ it.ops, 1 ≤ s5OpDF op) :
    it.dF = it.u1 + s5ItemO it := by
  rcases it with ⟨deg, ops⟩
  dsimp only [S5Item.dF, S5Item.u1, s5ItemU1, s5ItemO] at h1 ⊢
  induction ops with
  | nil => simp [s5OpsDF]
  | cons a r ih =>
    have ha := h1 a (by simp)
    have ihr := ih (fun q hq => h1 q (by simp [hq]))
    simp only [s5OpsDF, List.filter_cons]
    by_cases h2 : 2 ≤ s5OpDF a
    · simp [h2, show ¬ s5OpDF a = 1 by clear * - h2; omega]; clear * - ihr; omega
    · have heq1 : s5OpDF a = 1 := by clear * - ha h2; omega
      simp [heq1]; clear * - ihr; omega


private lemma s5Item_u1_only_O0 (it : S5Item) (h1 : ∀ op ∈ it.ops, s5OpDF op = 1) :
    s5ItemO it = 0 ∧ it.u1 = it.dF := by
  have hO : s5ItemO it = 0 := by
    dsimp only [s5ItemO]
    have hflt : it.ops.filter (fun op => decide (2 ≤ s5OpDF op)) = [] :=
      List.filter_eq_nil_iff.mpr (fun q hq => by simp [h1 q hq])
    simp [hflt]
  have hsp := s5Item_dF_eq_u1_add_O it (fun q hq => by rw [h1 q hq])
  exact ⟨hO, by clear * - hO hsp; omega⟩


private lemma s5_dmge3_deg2_cost_le {M p q t b₁ c₁ Dm Db Dc Bu Cu C_ic d00 eci : ℕ}
    (hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (hsum_f : p + q + t = (2 * M + 1) + Db + Dc + b₁ + c₁)
    (_hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + Db + Dc) (hBu_le : 2 * Bu ≤ Db + 1) (hBu_Db : Bu ≤ Db)
    (hCic_lb : Dm + 1 ≤ C_ic) (hCu_Dc : C_ic + Cu ≤ Dc)
    (hcase : (Cu ≤ C_ic ∧ eci ≤ b₁ ∧ 2 * eci ≤ 3 + d00 + b₁ ∧ d00 + 3 ≤ M + c₁) ∨
      (eci = 0 ∧ (Cu ≤ C_ic + Dm ∨ 2 * Cu + Dm ≤ Dc + 1))) :
    1 + (Bu + Cu) + eci ≤ (t - M) + q - 1 := by
  have hR_lb : M + 2 * Db + 2 * Dc + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1 := by
    clear * - hM3 hpq hq3 hqt hMt1 hsum_f; omega
  set R := (t - M) + q - 1
  rcases hcase with ⟨hCu, heci_b1, h2eci, hd00⟩ | ⟨heci0, hCu | hCu2⟩
  · clear * - hM3 hb1 hc1 hDm3 hR_lb hBu_le hBu_Db hCic_lb hCu_Dc hCu heci_b1 h2eci hd00; omega
  · clear * - hM3 hb1 hc1 hDm3 hR_lb hBu_le hBu_Db hCic_lb hCu_Dc heci0 hCu; omega
  · clear * - hM3 hb1 hc1 hDm3 hR_lb hBu_le hBu_Db hCic_lb hCu_Dc heci0 hCu2; omega


private lemma s5_dmge3_c2_bule_cost_le {M p q t b₁ c₁ Dm Db Dc B0 Bu C0 Cu ebi : ℕ}
    (hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (hsum_f : p + q + t = (2 * M + 1) + Db + Dc + b₁ + c₁)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + Db + Dc) (hBu_le : Bu ≤ B0) (hB_sum : B0 + Bu ≤ Db)
    (hCu_ub : Cu ≤ C0 + Dm) (hC_sum : C0 + Cu ≤ Dc) (_hDm_Dc : Dm ≤ Dc)
    (hDm_or : Dm - 2 ≤ B0 ∨ Cu + Dm ≤ Dc)
    (_hDb_bud : Db + 3 ≤ M + b₁)
    (hebi_c1 : ebi ≤ c₁) (hM3_ebi : M = 3 → 2 * ebi ≤ b₁ + c₁)
    (hM4_ebi : M = 4 → 2 * ebi ≤ b₁ + c₁ + 1) (h2ebi : 2 * ebi ≤ b₁ + c₁ + 2) :
    1 + (Bu + Cu) + ebi ≤ (t - M) + q - 1 := by
  have hR_lb : M + 2 * Db + 2 * Dc + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1 := by
    clear * - hM3 hpq hq3 hqt hMt1 hsum_f; omega
  have hCap' : 3 * Dm ≤ b₁ + c₁ + Db + Dc + 2 := by clear * - hCap_df hDm3; omega
  set R := (t - M) + q - 1
  rcases hDm_or with hB0_dm | hCu_dm
  · by_cases h3 : M = 3
    · have := hM3_ebi h3; clear * - h3 hb1 hDm3 hR_lb hCap' hBu_le hB_sum hCu_ub hC_sum hB0_dm hebi_c1 this; omega
    · by_cases h4 : M = 4
      · have := hM4_ebi h4; clear * - h4 hb1 hDm3 hR_lb hCap' hBu_le hB_sum hCu_ub hC_sum hB0_dm hebi_c1 this; omega
      · have h5 : 5 ≤ M := by clear * - hM3 h3 h4; omega
        clear * - h5 hb1 hDm3 hR_lb hCap' hBu_le hB_sum hCu_ub hC_sum hB0_dm hebi_c1 h2ebi; omega
  · by_cases h3 : M = 3
    · have := hM3_ebi h3; clear * - h3 hb1 hDm3 hR_lb hCap' hBu_le hB_sum hCu_ub hC_sum hCu_dm hebi_c1 this; omega
    · by_cases h4 : M = 4
      · have := hM4_ebi h4; clear * - h4 hb1 hDm3 hR_lb hCap' hBu_le hB_sum hCu_ub hC_sum hCu_dm hebi_c1 this; omega
      · have h5 : 5 ≤ M := by clear * - hM3 h3 h4; omega
        clear * - h5 hb1 hDm3 hR_lb hCap' hBu_le hB_sum hCu_ub hC_sum hCu_dm hebi_c1 h2ebi; omega


private lemma s5_dmge3_c2_bugt_swap_le {M p q t b₁ c₁ Dm Db Dc B0 Bu C0 Cu wb wb' : ℕ}
    (hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (_hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (hsum_f : p + q + t = (2 * M + 1) + Db + Dc + b₁ + c₁)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + Db + Dc)
    (_hBu_gt : B0 < Bu) (hB_sum : B0 + Bu ≤ Db) (hC_sum : C0 + Cu ≤ Dc) (_hDm_Dc : Dm ≤ Dc)
    (hCu_or : (Cu ≤ C0 + Dm ∧ (Dm - 2 ≤ B0 ∨ Cu + Dm ≤ Dc)) ∨ 2 * Cu + Dm ≤ Dc + 1)
    (_hDb_bud : Db + 3 ≤ M + b₁)
    (_hwb_le : wb ≤ c₁) (hwb'_le : wb' ≤ c₁)
    (hM3_wb : M = 3 → 2 * wb ≤ b₁ + c₁) (hM4_wb : M = 4 → 2 * wb ≤ b₁ + c₁ + 1)
    (h2wb : 2 * wb ≤ b₁ + c₁ + 2)
    (hgt : (t - M) + q - 1 < 1 + (Bu + Cu) + wb) :
    1 + (B0 + Cu) + wb' ≤ (t - M) + q - 1 := by
  have hR_lb : M + 2 * Db + 2 * Dc + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1 := by
    clear * - hM3 hpq hq3 hqt hMt1 hsum_f; omega
  have hCap' : 3 * Dm ≤ b₁ + c₁ + Db + Dc + 2 := by clear * - hCap_df hDm3; omega
  set R := (t - M) + q - 1
  rcases hCu_or with ⟨hCu_ub, hB0_dm | hCu_dm⟩ | hCu2
  · by_cases h3 : M = 3
    · have := hM3_wb h3; clear * - h3 hgt this hwb'_le hB_sum hCap' hC_sum hCu_ub hB0_dm hR_lb hb1 hDm3; omega
    · by_cases h4 : M = 4
      · have := hM4_wb h4; clear * - h4 hgt this hwb'_le hB_sum hCap' hC_sum hCu_ub hB0_dm hR_lb hb1 hDm3; omega
      · have h5 : 5 ≤ M := by clear * - hM3 h3 h4; omega
        clear * - h5 hgt h2wb hwb'_le hB_sum hCap' hC_sum hCu_ub hB0_dm hR_lb hb1 hDm3; omega
  · by_cases h3 : M = 3
    · have := hM3_wb h3; clear * - h3 hgt this hwb'_le hB_sum hCap' hC_sum hCu_ub hCu_dm hR_lb hb1 hDm3; omega
    · by_cases h4 : M = 4
      · have := hM4_wb h4; clear * - h4 hgt this hwb'_le hB_sum hCap' hC_sum hCu_ub hCu_dm hR_lb hb1 hDm3; omega
      · have h5 : 5 ≤ M := by clear * - hM3 h3 h4; omega
        clear * - h5 hgt h2wb hwb'_le hB_sum hCap' hC_sum hCu_ub hCu_dm hR_lb hb1 hDm3; omega
  · by_cases h3 : M = 3
    · have := hM3_wb h3; clear * - h3 hgt this hwb'_le hB_sum hCap' hC_sum hCu2 hR_lb hb1 hDm3; omega
    · by_cases h4 : M = 4
      · have := hM4_wb h4; clear * - h4 hgt this hwb'_le hB_sum hCap' hC_sum hCu2 hR_lb hb1 hDm3; omega
      · have h5 : 5 ≤ M := by clear * - hM3 h3 h4; omega
        clear * - h5 hgt h2wb hwb'_le hB_sum hCap' hC_sum hCu2 hR_lb hb1 hDm3; omega


private lemma s5_dmge3_branch2_bu_gt_b0 {M p q t sr b₁ c₁ xb Dm Db Dc B0 Bu C_ic Cu ebi eci : ℕ}
    (hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (hsum_f : p + q + t = (2 * M + 1) + Db + Dc + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) (hxb2 : 2 ≤ xb)
    (hxb_sum : M * (xb - 2) ≤ 1 + sr + c₁)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + Db + Dc) (hB_sum : B0 + Bu ≤ Db) (_hDb_bud : 3 + sr + Db ≤ M + b₁)
    (hCic_lb : Dm + 1 ≤ C_ic) (hC_sum : C_ic + Cu ≤ Dc)
    (hCu_case : Cu ≤ C_ic ∨ (eci = 0 ∧ (Cu ≤ C_ic + Dm ∨ 2 * Cu + Dm ≤ Dc + 1)))
    (hW_case :
      (ebi = 0 ∧ eci ≤ b₁ ∧ 2 * eci ≤ 1 + sr + b₁ + xb) ∨
      (eci = 0 ∧ ebi ≤ c₁ ∧ 2 * ebi ≤ 1 + sr + c₁) ∨
      (ebi + (xb - 3) ≤ c₁ ∧ 2 * ebi ≤ c₁ + 1 ∧ eci ≤ b₁ ∧ 2 * eci ≤ b₁ + xb + 1))
    (hgt : (t - M) + q - 1 < 1 + (Bu + Cu) + (ebi + eci)) :
    B0 < Bu := by
  by_contra hle
  have hBu_le : Bu ≤ B0 := Nat.le_of_not_lt hle
  have hR_lb : M + 2 * Db + 2 * Dc + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1 := by
    clear * - hM3 hpq hq3 hqt hMt1 hsum_f; omega
  have hCap' : 3 * Dm ≤ b₁ + c₁ + Db + Dc + 2 := by clear * - hCap_df hDm3; omega
  have hxb_case : xb = 2 ∨ (3 ≤ xb ∧ M + 3 * xb ≤ 10 + sr + c₁) := by
    by_cases h2 : xb = 2
    · exact Or.inl h2
    · right
      have h1 : 3 ≤ xb := by clear * - hxb2 h2; omega
      have hmul : M + 3 * (xb - 3) ≤ M * (xb - 2) := by
        have hm3 : 3 * (xb - 3) ≤ M * (xb - 3) := Nat.mul_le_mul_right (xb - 3) hM3
        have heq : M * (xb - 2) = M + M * (xb - 3) := by
          conv_lhs => rw [show xb - 2 = 1 + (xb - 3) by clear * - h1; omega, Nat.mul_add, mul_one]
        clear * - hm3 heq; omega
      exact ⟨h1, by clear * - hmul hxb_sum h1; omega⟩
  have hcontra : ∀ R : ℕ, M + 2 * Db + 2 * Dc + 2 * b₁ + 2 * c₁ ≤ 3 * R + 1 →
      R < 1 + (Bu + Cu) + (ebi + eci) → False := by
    intro R hR hgt'
    have hgt1 : R + 1 ≤ 1 + (Bu + Cu) + (ebi + eci) := by clear * - hgt'; omega
    rcases hCu_case with hCu_le | ⟨heci0, hCu_d2 | hCu_2⟩
    · rcases hW_case with ⟨hebi0, heci_b1, h2eci⟩ | ⟨heci0, hebi_c1, h2ebi⟩ | ⟨hebi_c1, h2ebi, heci_b1, h2eci⟩
      · rcases hxb_case with hxb_e | ⟨hxb3, hxb_l⟩
        · clear * - hBu_le hM3 hb1 hc1 hDm3 hR hCap' hsrc hsrb hxb_e hB_sum _hDb_bud hCic_lb hC_sum hCu_le hebi0 heci_b1 h2eci hgt1; linarith
        · clear * - hBu_le hM3 hb1 hc1 hDm3 hR hCap' hsrc hsrb hxb3 hxb_l hB_sum _hDb_bud hCic_lb hC_sum hCu_le hebi0 heci_b1 h2eci hgt1; linarith
      · clear * - hBu_le hM3 hb1 hc1 hDm3 hR hCap' hsrc hsrb hB_sum _hDb_bud hCic_lb hC_sum hCu_le heci0 hebi_c1 h2ebi hgt1; linarith
      · have hebi_c : ebi ≤ c₁ := by clear * - hebi_c1; omega
        have hebi_x : ebi + xb ≤ c₁ + 3 := by clear * - hebi_c1; omega
        rcases hxb_case with hxb_e | ⟨hxb3, hxb_l⟩
        · clear * - hBu_le hM3 hb1 hc1 hDm3 hR hCap' hsrc hsrb hxb_e hB_sum _hDb_bud hCic_lb hC_sum hCu_le hebi_c h2ebi heci_b1 h2eci hgt1; linarith
        · clear * - hBu_le hM3 hb1 hc1 hDm3 hR hCap' hsrc hsrb hxb3 hxb_l hB_sum _hDb_bud hCic_lb hC_sum hCu_le hebi_c hebi_x h2ebi heci_b1 h2eci hgt1; linarith
    · rcases hW_case with ⟨hebi0, _, _⟩ | ⟨_, hebi_c1, h2ebi⟩ | ⟨hebi_c1, h2ebi, _, _⟩
      · clear * - hBu_le hM3 hb1 hc1 hDm3 hR hCap' hB_sum _hDb_bud hCic_lb hC_sum heci0 hCu_d2 hebi0 hgt1; linarith
      · clear * - hBu_le hM3 hb1 hc1 hDm3 hR hCap' hsrc hsrb hB_sum _hDb_bud hCic_lb hC_sum heci0 hCu_d2 hebi_c1 h2ebi hgt1; linarith
      · have hebi_c : ebi ≤ c₁ := by clear * - hebi_c1; omega
        clear * - hBu_le hM3 hb1 hc1 hDm3 hR hCap' hB_sum _hDb_bud hCic_lb hC_sum heci0 hCu_d2 hebi_c h2ebi hgt1; linarith
    · rcases hW_case with ⟨hebi0, _, _⟩ | ⟨_, hebi_c1, h2ebi⟩ | ⟨hebi_c1, h2ebi, _, _⟩
      · clear * - hBu_le hM3 hb1 hc1 hDm3 hR hCap' hB_sum _hDb_bud hCic_lb hC_sum heci0 hCu_2 hebi0 hgt1; linarith
      · clear * - hBu_le hM3 hb1 hc1 hDm3 hR hCap' hsrc hsrb hB_sum _hDb_bud hCic_lb hC_sum heci0 hCu_2 hebi_c1 h2ebi hgt1; linarith
      · have hebi_c : ebi ≤ c₁ := by clear * - hebi_c1; omega
        clear * - hBu_le hM3 hb1 hc1 hDm3 hR hCap' hB_sum _hDb_bud hCic_lb hC_sum heci0 hCu_2 hebi_c h2ebi hgt1; linarith
  exact hcontra ((t - M) + q - 1) hR_lb hgt


private lemma s5_rebalance_d0 {M sr b₁ c₁ eb0 ec0 : ℕ} (_hM3 : 3 ≤ M)
    (b_sw c_sw : List S5Item) (hbswl : b_sw.length = M) (hcswl : c_sw.length = M)
    (di ebi eci : List ℕ) (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hdt : di.sum = sr)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + ebi[i]'(hebl.symm ▸ hi) = (b_sw[i + 1]'(s5_succ_lt hbswl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) = (c_sw[i + 1]'(s5_succ_lt hcswl hi)).deg)
    (hebt : eb0 + ebi.sum = c₁) (hect : ec0 + eci.sum = b₁) :
    ∃ (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      di'.sum = sr ∧
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(hdil'.symm ▸ hi) + ebi'[i]'(hebl'.symm ▸ hi) = (b_sw[i + 1]'(s5_succ_lt hbswl hi)).deg ∧
        2 + di'[i]'(hdil'.symm ▸ hi) + eci'[i]'(hecl'.symm ▸ hi) = (c_sw[i + 1]'(s5_succ_lt hcswl hi)).deg) ∧
      eb0 + ebi'.sum = c₁ ∧ ec0 + eci'.sum = b₁ ∧
      (∀ i j : Fin (M - 1), 0 < di'[j.val]'(hdil'.symm ▸ j.isLt) →
        ebi'[i.val]'(hebl'.symm ▸ i.isLt) = 0 ∨ eci'[i.val]'(hecl'.symm ▸ i.isLt) = 0 ∨
        ebi'[i.val]'(hebl'.symm ▸ i.isLt) + eci'[i.val]'(hecl'.symm ▸ i.isLt) ≤
          ebi'[j.val]'(hebl'.symm ▸ j.isLt) + eci'[j.val]'(hecl'.symm ▸ j.isLt) + 2) := by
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
  suffices hmain : ∀ (P : ℕ) (di ebi eci : List ℕ)
      (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1),
      (∑ k : Fin (M - 1), (ebi[k.val]'(hebl.symm ▸ k.isLt) + eci[k.val]'(hecl.symm ▸ k.isLt)) *
        (ebi[k.val]'(hebl.symm ▸ k.isLt) + eci[k.val]'(hecl.symm ▸ k.isLt))) = P →
      di.sum = sr →
      (∀ i (hi : i < M - 1),
        2 + di[i]'(hdil.symm ▸ hi) + ebi[i]'(hebl.symm ▸ hi) = (b_sw[i + 1]'(s5_succ_lt hbswl hi)).deg ∧
        2 + di[i]'(hdil.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) = (c_sw[i + 1]'(s5_succ_lt hcswl hi)).deg) →
      eb0 + ebi.sum = c₁ → ec0 + eci.sum = b₁ →
      ∃ (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
        di'.sum = sr ∧
        (∀ i (hi : i < M - 1),
          2 + di'[i]'(hdil'.symm ▸ hi) + ebi'[i]'(hebl'.symm ▸ hi) = (b_sw[i + 1]'(s5_succ_lt hbswl hi)).deg ∧
          2 + di'[i]'(hdil'.symm ▸ hi) + eci'[i]'(hecl'.symm ▸ hi) = (c_sw[i + 1]'(s5_succ_lt hcswl hi)).deg) ∧
        eb0 + ebi'.sum = c₁ ∧ ec0 + eci'.sum = b₁ ∧
        (∀ i j : Fin (M - 1), 0 < di'[j.val]'(hdil'.symm ▸ j.isLt) →
          ebi'[i.val]'(hebl'.symm ▸ i.isLt) = 0 ∨ eci'[i.val]'(hecl'.symm ▸ i.isLt) = 0 ∨
          ebi'[i.val]'(hebl'.symm ▸ i.isLt) + eci'[i.val]'(hecl'.symm ▸ i.isLt) ≤
            ebi'[j.val]'(hebl'.symm ▸ j.isLt) + eci'[j.val]'(hecl'.symm ▸ j.isLt) + 2) from
    hmain _ di ebi eci hdil hebl hecl rfl hdt hpt hebt hect
  intro P
  induction P using Nat.strong_induction_on with
  | h P ih =>
    intro di ebi eci hdil hebl hecl hP hdt hpt hebt hect
    by_cases hok : ∀ i j : Fin (M - 1), 0 < di[j.val]'(hdil.symm ▸ j.isLt) →
        ebi[i.val]'(hebl.symm ▸ i.isLt) = 0 ∨ eci[i.val]'(hecl.symm ▸ i.isLt) = 0 ∨
        ebi[i.val]'(hebl.symm ▸ i.isLt) + eci[i.val]'(hecl.symm ▸ i.isLt) ≤
          ebi[j.val]'(hebl.symm ▸ j.isLt) + eci[j.val]'(hecl.symm ▸ j.isLt) + 2
    · exact ⟨di, ebi, eci, hdil, hebl, hecl, hdt, hpt, hebt, hect, hok⟩
    · push Not at hok
      rcases hok with ⟨i, j, hdj, hbi, hci, hgap⟩
      have hij : i ≠ j := by intro he; subst he; omega
      have hij_v : i.val ≠ j.val := fun h => hij (Fin.ext h)
      set di1 := (di.set i.val (di[i.val]'(hdil.symm ▸ i.isLt) + 1)).set j.val (di[j.val]'(hdil.symm ▸ j.isLt) - 1)
      set ebi1 := (ebi.set i.val (ebi[i.val]'(hebl.symm ▸ i.isLt) - 1)).set j.val (ebi[j.val]'(hebl.symm ▸ j.isLt) + 1)
      set eci1 := (eci.set i.val (eci[i.val]'(hecl.symm ▸ i.isLt) - 1)).set j.val (eci[j.val]'(hecl.symm ▸ j.isLt) + 1)
      have hdil1 : di1.length = M - 1 := by simp [di1, hdil]
      have hebl1 : ebi1.length = M - 1 := by simp [ebi1, hebl]
      have hecl1 : eci1.length = M - 1 := by simp [eci1, hecl]
      have hdi1_sum : di1.sum = sr := by
        have h1 := hsum_set di i.val (by clear * - i hdil; omega) (di[i.val]'(hdil.symm ▸ i.isLt) + 1)
        have h2 := hsum_set (di.set i.val (di[i.val]'(hdil.symm ▸ i.isLt) + 1)) j.val (by simp [hdil]) (di[j.val]'(hdil.symm ▸ j.isLt) - 1)
        rw [List.getElem_set_of_ne hij_v] at h2
        dsimp only [di1]; clear * - h1 h2 hdt hdj; omega
      have hebi1_sum : eb0 + ebi1.sum = c₁ := by
        have h1 := hsum_set ebi i.val (by clear * - i hebl; omega) (ebi[i.val]'(hebl.symm ▸ i.isLt) - 1)
        have h2 := hsum_set (ebi.set i.val (ebi[i.val]'(hebl.symm ▸ i.isLt) - 1)) j.val (by simp [hebl]) (ebi[j.val]'(hebl.symm ▸ j.isLt) + 1)
        rw [List.getElem_set_of_ne hij_v] at h2
        dsimp only [ebi1]; clear * - h1 h2 hebt hbi; omega
      have heci1_sum : ec0 + eci1.sum = b₁ := by
        have h1 := hsum_set eci i.val (by clear * - i hecl; omega) (eci[i.val]'(hecl.symm ▸ i.isLt) - 1)
        have h2 := hsum_set (eci.set i.val (eci[i.val]'(hecl.symm ▸ i.isLt) - 1)) j.val (by simp [hecl]) (eci[j.val]'(hecl.symm ▸ j.isLt) + 1)
        rw [List.getElem_set_of_ne hij_v] at h2
        dsimp only [eci1]; clear * - h1 h2 hect hci; omega
      have hget_di : ∀ k (hk : k < M - 1), di1[k]'(hdil1.symm ▸ hk) =
          if k = j.val then di[j.val]'(hdil.symm ▸ j.isLt) - 1
          else if k = i.val then di[i.val]'(hdil.symm ▸ i.isLt) + 1
          else di[k]'(hdil.symm ▸ hk) := fun k hk => by
        dsimp only [di1]
        by_cases hkj : k = j.val
        · subst hkj; simp [List.getElem_set_self]
        · rw [List.getElem_set_of_ne (Ne.symm hkj)]
          by_cases hki : k = i.val
          · subst hki; simp [hkj, List.getElem_set_self]
          · simp [hkj, hki, List.getElem_set_of_ne (Ne.symm hki)]
      have hget_eb : ∀ k (hk : k < M - 1), ebi1[k]'(hebl1.symm ▸ hk) =
          if k = j.val then ebi[j.val]'(hebl.symm ▸ j.isLt) + 1
          else if k = i.val then ebi[i.val]'(hebl.symm ▸ i.isLt) - 1
          else ebi[k]'(hebl.symm ▸ hk) := fun k hk => by
        dsimp only [ebi1]
        by_cases hkj : k = j.val
        · subst hkj; simp [List.getElem_set_self]
        · rw [List.getElem_set_of_ne (Ne.symm hkj)]
          by_cases hki : k = i.val
          · subst hki; simp [hkj, List.getElem_set_self]
          · simp [hkj, hki, List.getElem_set_of_ne (Ne.symm hki)]
      have hget_ec : ∀ k (hk : k < M - 1), eci1[k]'(hecl1.symm ▸ hk) =
          if k = j.val then eci[j.val]'(hecl.symm ▸ j.isLt) + 1
          else if k = i.val then eci[i.val]'(hecl.symm ▸ i.isLt) - 1
          else eci[k]'(hecl.symm ▸ hk) := fun k hk => by
        dsimp only [eci1]
        by_cases hkj : k = j.val
        · subst hkj; simp [List.getElem_set_self]
        · rw [List.getElem_set_of_ne (Ne.symm hkj)]
          by_cases hki : k = i.val
          · subst hki; simp [hkj, List.getElem_set_self]
          · simp [hkj, hki, List.getElem_set_of_ne (Ne.symm hki)]
      have hpt1 : ∀ k (hk : k < M - 1),
          2 + di1[k]'(hdil1.symm ▸ hk) + ebi1[k]'(hebl1.symm ▸ hk) = (b_sw[k + 1]'(s5_succ_lt hbswl hk)).deg ∧
          2 + di1[k]'(hdil1.symm ▸ hk) + eci1[k]'(hecl1.symm ▸ hk) = (c_sw[k + 1]'(s5_succ_lt hcswl hk)).deg := fun k hk => by
        rw [hget_di k hk, hget_eb k hk, hget_ec k hk]
        by_cases hkj : k = j.val
        · subst hkj; simp only [↓reduceIte]; have := hpt j.val j.isLt; clear * - this hdj; omega
        · by_cases hki : k = i.val
          · subst hki; simp only [hkj, ↓reduceIte]; have := hpt i.val i.isLt; clear * - this hbi hci; omega
          · simp only [hkj, hki, ↓reduceIte]; exact hpt k hk
      let f0 : Fin (M - 1) → ℕ := fun k =>
        (ebi[k.val]'(hebl.symm ▸ k.isLt) + eci[k.val]'(hecl.symm ▸ k.isLt)) *
        (ebi[k.val]'(hebl.symm ▸ k.isLt) + eci[k.val]'(hecl.symm ▸ k.isLt))
      let f1 : Fin (M - 1) → ℕ := fun k =>
        (ebi1[k.val]'(hebl1.symm ▸ k.isLt) + eci1[k.val]'(hecl1.symm ▸ k.isLt)) *
        (ebi1[k.val]'(hebl1.symm ▸ k.isLt) + eci1[k.val]'(hecl1.symm ▸ k.isLt))
      have hP1_lt : ∑ k : Fin (M - 1), f1 k < P := by
        rw [← hP]
        have hs0 : ∑ k : Fin (M - 1), f0 k = f0 i + f0 j + ∑ k ∈ (Finset.univ.erase i).erase j, f0 k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]; ring
        have hs1 : ∑ k : Fin (M - 1), f1 k = f1 i + f1 j + ∑ k ∈ (Finset.univ.erase i).erase j, f1 k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]; ring
        have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, f1 k = ∑ k ∈ (Finset.univ.erase i).erase j, f0 k :=
          Finset.sum_congr rfl (fun k hk => by
            have hkj : k.val ≠ j.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
            have hki : k.val ≠ i.val := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
            dsimp only [f1, f0]; rw [hget_eb k.val k.isLt, hget_ec k.val k.isLt]; simp [hkj, hki])
        have hfi : f1 i = (ebi[i.val]'(hebl.symm ▸ i.isLt) + eci[i.val]'(hecl.symm ▸ i.isLt) - 2) *
            (ebi[i.val]'(hebl.symm ▸ i.isLt) + eci[i.val]'(hecl.symm ▸ i.isLt) - 2) := by
          dsimp only [f1]; rw [hget_eb i.val i.isLt, hget_ec i.val i.isLt]
          simp only [hij_v, ↓reduceIte]; congr 1 <;> (clear * - hbi hci; omega)
        have hfj : f1 j = (ebi[j.val]'(hebl.symm ▸ j.isLt) + eci[j.val]'(hecl.symm ▸ j.isLt) + 2) *
            (ebi[j.val]'(hebl.symm ▸ j.isLt) + eci[j.val]'(hecl.symm ▸ j.isLt) + 2) := by
          dsimp only [f1]; rw [hget_eb j.val j.isLt, hget_ec j.val j.isLt]
          simp only [↓reduceIte]; congr 1 <;> omega
        have hlt2 : f1 i + f1 j < f0 i + f0 j := by
          have hsq : ∀ a b : ℕ, b + 3 ≤ a → (a - 2) * (a - 2) + (b + 2) * (b + 2) < a * a + b * b := by
            clear * -; intro a b h; rcases Nat.exists_eq_add_of_le (show 2 ≤ a by omega) with ⟨k, rfl⟩
            simp only [Nat.add_sub_cancel_left]; nlinarith
          rw [hfi, hfj]; dsimp only [f0]
          exact hsq _ _ (by clear * - hgap; omega)
        rw [hs0, hs1, hrest]; omega
      exact ih (∑ k : Fin (M - 1), f1 k) hP1_lt di1 ebi1 eci1 hdil1 hebl1 hecl1 rfl hdi1_sum hpt1 hebi1_sum heci1_sum


private lemma s5_rebalance_alloc {M sr b₁ c₁ d00 ds de eb0 ec0 : ℕ} (hM3 : 3 ≤ M)
    (b_sw c_sw : List S5Item) (hbswl : b_sw.length = M) (hcswl : c_sw.length = M)
    (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hdt : d00 + ds + de + di.sum = sr)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) =
        (b_sw[i + 1]'(s5_succ_lt hbswl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) =
        (c_sw[i + 1]'(s5_succ_lt hcswl hi)).deg)
    (hebt : eb0 + ebi.sum = c₁) (hect : ec0 + eci.sum = b₁)
    (hxor : 0 < d00 + ds + de → ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) = 0 ∨ eci[i]'(hecl.symm ▸ hi) = 0) :
    ∃ (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      d00 + ds + de + di'.sum = sr ∧
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je.val then de else 0) + ebi'[i]'(hebl'.symm ▸ hi) =
          (b_sw[i + 1]'(s5_succ_lt hbswl hi)).deg ∧
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js.val then ds else 0) + eci'[i]'(hecl'.symm ▸ hi) =
          (c_sw[i + 1]'(s5_succ_lt hcswl hi)).deg) ∧
      eb0 + ebi'.sum = c₁ ∧ ec0 + eci'.sum = b₁ ∧
      (0 < d00 + ds + de → ∀ i (hi : i < M - 1), ebi'[i]'(hebl'.symm ▸ hi) = 0 ∨ eci'[i]'(hecl'.symm ▸ hi) = 0) ∧
      (¬ 0 < d00 + ds + de → ∀ v : Fin (M - 1),
        ebi'[v.val]'(hebl'.symm ▸ v.isLt) = 0 ∨ eci'[v.val]'(hecl'.symm ▸ v.isLt) = 0 ∨
        (0 < ebi'[v.val]'(hebl'.symm ▸ v.isLt) ∧ 0 < eci'[v.val]'(hecl'.symm ▸ v.isLt) ∧
          2 * (ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt)) ≤ b₁ + c₁ + 2) ∨
        (di'[v.val]'(hdil'.symm ▸ v.isLt) = sr ∧ ∀ w : Fin (M - 1), w ≠ v → di'[w.val]'(hdil'.symm ▸ w.isLt) = 0)) := by
  by_cases hdp : 0 < d00 + ds + de
  · exact ⟨di, ebi, eci, hdil, hebl, hecl, hdt, hpt, hebt, hect, hxor, fun h => (h hdp).elim⟩
  · have hds0 : ds = 0 := by omega
    have hde0 : de = 0 := by omega
    have hdt0 : di.sum = sr := by omega
    have hpt0 : ∀ i (hi : i < M - 1),
        2 + di[i]'(hdil.symm ▸ hi) + ebi[i]'(hebl.symm ▸ hi) = (b_sw[i + 1]'(s5_succ_lt hbswl hi)).deg ∧
        2 + di[i]'(hdil.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) = (c_sw[i + 1]'(s5_succ_lt hcswl hi)).deg := fun i hi => by
      have := hpt i hi; simp only [hds0, hde0, ite_self, add_zero] at this; exact this
    rcases s5_rebalance_d0 hM3 b_sw c_sw hbswl hcswl di ebi eci hdil hebl hecl hdt0 hpt0 hebt hect with
      ⟨di', ebi', eci', hdil', hebl', hecl', hdt', hpt', hebt', hect', hbal⟩
    refine ⟨di', ebi', eci', hdil', hebl', hecl', by omega, fun i hi => by
        simp only [hds0, hde0, ite_self, add_zero]; exact hpt' i hi,
      hebt', hect', fun h => (hdp h).elim, fun _ v => ?_⟩
    by_cases hzero : ebi'[v.val]'(hebl'.symm ▸ v.isLt) = 0 ∨ eci'[v.val]'(hecl'.symm ▸ v.isLt) = 0
    · rcases hzero with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · push Not at hzero
      by_cases hex : ∃ w : Fin (M - 1), w ≠ v ∧ 0 < di'[w.val]'(hdil'.symm ▸ w.isLt)
      · right; right; left
        refine ⟨Nat.pos_of_ne_zero hzero.1, Nat.pos_of_ne_zero hzero.2, ?_⟩
        rcases hex with ⟨w, hwv, hdw⟩
        have hle := (hbal v w hdw).resolve_left hzero.1 |>.resolve_left hzero.2
        have hpair_b : ebi'[v.val]'(hebl'.symm ▸ v.isLt) + ebi'[w.val]'(hebl'.symm ▸ w.isLt) ≤ ebi'.sum := by
          have hof : ebi' = List.ofFn (fun k : Fin (M - 1) => ebi'[k.val]'(hebl'.symm ▸ k.isLt)) := by
            apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
          rw [congrArg List.sum hof, List.sum_ofFn]
          have hs := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => ebi'[k.val]'(hebl'.symm ▸ k.isLt))
            (Finset.subset_univ ({v, w} : Finset (Fin (M - 1))))
          rw [Finset.sum_pair hwv.symm] at hs; exact hs
        have hpair_c : eci'[v.val]'(hecl'.symm ▸ v.isLt) + eci'[w.val]'(hecl'.symm ▸ w.isLt) ≤ eci'.sum := by
          have hof : eci' = List.ofFn (fun k : Fin (M - 1) => eci'[k.val]'(hecl'.symm ▸ k.isLt)) := by
            apply List.ext_getElem (by simp [hecl']); intro i hi _; simp
          rw [congrArg List.sum hof, List.sum_ofFn]
          have hs := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => eci'[k.val]'(hecl'.symm ▸ k.isLt))
            (Finset.subset_univ ({v, w} : Finset (Fin (M - 1))))
          rw [Finset.sum_pair hwv.symm] at hs; exact hs
        clear * - hle hpair_b hpair_c hebt' hect'; omega
      · right; right; right
        push Not at hex
        have hall0 : ∀ w : Fin (M - 1), w ≠ v → di'[w.val]'(hdil'.symm ▸ w.isLt) = 0 := fun w hw => by
          have := hex w hw; omega
        have hdv : di'[v.val]'(hdil'.symm ▸ v.isLt) = sr := by
          have hof : di' = List.ofFn (fun k : Fin (M - 1) => di'[k.val]'(hdil'.symm ▸ k.isLt)) := by
            apply List.ext_getElem (by simp [hdil']); intro i hi _; simp
          have hs : di'.sum = di'[v.val]'(hdil'.symm ▸ v.isLt) := by
            rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
            simp [Finset.sum_eq_zero (fun w hw => hall0 w (Finset.ne_of_mem_erase hw))]
          omega
        exact ⟨hdv, hall0⟩


private lemma s5_dmge3_bc_both_cost_le_t1 {M sr b₁ c₁ xb yc Dm Db Dc Bv Cv C_ic ebi eci R : ℕ}
    (hM3 : 3 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (hR : M + 2 * Db + 2 * Dc + 2 * b₁ + 2 * c₁ ≤ 3 * R + 1)
    (hCap' : 3 * Dm ≤ b₁ + c₁ + Db + Dc + 2)
    (hsrc : sr + 3 ≤ M + c₁) (_hsrb : sr + 3 ≤ M + b₁) (hxb2 : 2 ≤ xb) (hyc2 : 2 ≤ yc)
    (hxb_case : xb = 2 ∨ (3 ≤ xb ∧ M + 3 * xb ≤ 10 + sr + c₁))
    (hyc_case : yc = 2 ∨ (3 ≤ yc ∧ M + 3 * yc ≤ 10 + sr + b₁))
    (hDb_bud : 3 + sr + Db ≤ M + b₁)
    (hC_or_B : Dm + 1 ≤ C_ic ∨ (Dm ≤ Dc ∧ Bv + Dm ≤ Db + 2)) (hC_sum : C_ic + Cv ≤ Dc)
    (h2Bv : 2 * Bv + 1 ≤ Db)
    (hCv_c : Cv ≤ C_ic ∨ (eci = 0 ∧ yc = 2 ∧ (Cv ≤ C_ic + Dm ∨ 2 * Cv + Dm ≤ Dc + 1) ∧ (2 * Cv ≤ Dc ∨ ebi + (M - 2) ≤ c₁ + sr)))
    (hW :
      (ebi = 0 ∧ eci ≤ b₁ ∧ (2 * eci ≤ 1 + sr + b₁ ∨ (2 * eci ≤ 1 + sr + b₁ + xb ∧ (Dm + 1 ≤ C_ic ∨ Cv + 1 ≤ C_ic)))) ∨
      (eci = 0 ∧ ebi ≤ c₁ ∧ 2 * ebi ≤ 1 + sr + c₁ + yc) ∨
      (2 * (ebi + eci) ≤ b₁ + c₁ + 2) ∨
      (ebi + (xb - 3) + (M - 2) * (xb - 2) ≤ c₁ ∧ 2 * ebi + sr ≤ c₁ + yc + 1 ∧
       eci + (yc - 3) + (M - 2) * (yc - 2) ≤ b₁ ∧
       (2 * eci + sr ≤ b₁ + 1 ∨ (2 * eci + sr ≤ b₁ + xb + 1 ∧ (Dm + 1 ≤ C_ic ∨ Cv + 1 ≤ C_ic))))) :
    1 + (Bv + Cv) + (ebi + eci) ≤ R := by
  by_contra hgt
  have hgt' : R + 1 ≤ 1 + (Bv + Cv) + (ebi + eci) := by clear * - hgt; omega
  rcases hCv_c with hCv | ⟨hec0, hyc_eq2, hCv_dm | hCv_2, hCv_ex⟩
  · rcases hW with ⟨hebi0, heci_b1, h2eci_br1 | ⟨h2eci_br2, hCic_str⟩⟩ | ⟨heci0, hebi_c1, h2ebi⟩ | h2both | ⟨h1, h2, h3, h4_br1 | ⟨h4_br2, hCic_str⟩⟩
    · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hDb_bud hCic_lb hC_sum h2Bv hCv hebi0 heci_b1 h2eci_br1 hgt'; linarith
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv hebi0 heci_b1 h2eci_br1 hgt'; linarith
    · rcases hxb_case with hxb_e | ⟨hxb3, hxb_l⟩ <;> rcases hCic_str with hCic_lb | hCv_lt
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hDb_bud hCic_lb hC_sum h2Bv hCv hebi0 heci_b1 h2eci_br2 hgt'; linarith
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hDb_bud hCic_lb hC_sum h2Bv hCv_lt hebi0 heci_b1 h2eci_br2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_lt hebi0 heci_b1 h2eci_br2 hgt'; linarith
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hDb_bud hCic_lb hC_sum h2Bv hCv hebi0 heci_b1 h2eci_br2 hgt'; linarith
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hDb_bud hCic_lb hC_sum h2Bv hCv_lt hebi0 heci_b1 h2eci_br2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_lt hebi0 heci_b1 h2eci_br2 hgt'; linarith
    · rcases hyc_case with hyc_e | ⟨hyc3, hyc_l⟩ <;> rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_e hDb_bud hCic_lb hC_sum h2Bv hCv heci0 hebi_c1 h2ebi hgt'; linarith
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_e hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv heci0 hebi_c1 h2ebi hgt'; linarith
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc3 hyc_l hDb_bud hCic_lb hC_sum h2Bv hCv heci0 hebi_c1 h2ebi hgt'; linarith
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc3 hyc_l hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv heci0 hebi_c1 h2ebi hgt'; linarith
    · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hCic_lb hC_sum h2Bv hCv h2both hgt'; linarith
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv h2both hgt'; linarith
    · have hxb_m2 : xb ≤ (M - 2) * (xb - 2) + 2 := by
        have := Nat.mul_le_mul_right (xb - 2) (show 1 ≤ M - 2 by clear * - hM3; omega); clear * - this hxb2; omega
      have hyc_m2 : yc ≤ (M - 2) * (yc - 2) + 2 := by
        have := Nat.mul_le_mul_right (yc - 2) (show 1 ≤ M - 2 by clear * - hM3; omega); clear * - this hyc2; omega
      have h1a : ebi ≤ c₁ := by clear * - h1; omega
      have h1b : ebi + 2 * xb ≤ c₁ + 5 := by clear * - h1 hxb_m2 hxb2; omega
      have h3a : eci ≤ b₁ := by clear * - h3; omega
      have h3b : eci + 2 * yc ≤ b₁ + 5 := by clear * - h3 hyc_m2 hyc2; omega
      have h1M : 3 ≤ xb → ebi + M + 2 * xb ≤ c₁ + 8 := fun hxb3 => by
        have hmul : (M - 2) + (xb - 3) ≤ (M - 2) * (xb - 2) := by
          have hm1 : 1 * (xb - 3) ≤ (M - 2) * (xb - 3) := Nat.mul_le_mul_right (xb - 3) (by clear * - hM3; omega)
          have heq : (M - 2) * (xb - 2) = (M - 2) + (M - 2) * (xb - 3) := by
            conv_lhs => rw [show xb - 2 = 1 + (xb - 3) by clear * - hxb3; omega, Nat.mul_add, mul_one]
          clear * - hm1 heq; omega
        clear * - h1 hmul hxb3 hM3; omega
      have h3M : 3 ≤ yc → eci + M + 2 * yc ≤ b₁ + 8 := fun hyc3 => by
        have hmul : (M - 2) + (yc - 3) ≤ (M - 2) * (yc - 2) := by
          have hm1 : 1 * (yc - 3) ≤ (M - 2) * (yc - 3) := Nat.mul_le_mul_right (yc - 3) (by clear * - hM3; omega)
          have heq : (M - 2) * (yc - 2) = (M - 2) + (M - 2) * (yc - 3) := by
            conv_lhs => rw [show yc - 2 = 1 + (yc - 3) by clear * - hyc3; omega, Nat.mul_add, mul_one]
          clear * - hm1 heq; omega
        clear * - h3 hmul hyc3 hM3; omega
      rcases hxb_case with hxb_e | ⟨hxb3, hxb_l⟩ <;> rcases hyc_case with hyc_e | ⟨hyc3, hyc_l⟩ <;> rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hyc_e hDb_bud hCic_lb hC_sum h2Bv hCv h1a h1b h2 h3a h3b h4_br1 hgt'; linarith
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hyc_e hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv h1a h1b h2 h3a h3b h4_br1 hgt'; linarith
      · have h3m := h3M hyc3; clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hyc3 hyc_l hDb_bud hCic_lb hC_sum h2Bv hCv h1a h1b h2 h3a h3b h3m h4_br1 hgt'; linarith
      · have h3m := h3M hyc3; clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hyc3 hyc_l hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv h1a h1b h2 h3a h3b h3m h4_br1 hgt'; linarith
      · have h1m := h1M hxb3; clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hyc_e hDb_bud hCic_lb hC_sum h2Bv hCv h1a h1b h1m h2 h3a h3b h4_br1 hgt'; linarith
      · have h1m := h1M hxb3; clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hyc_e hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv h1a h1b h1m h2 h3a h3b h4_br1 hgt'; linarith
      · have h1m := h1M hxb3; have h3m := h3M hyc3; clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hyc3 hyc_l hDb_bud hCic_lb hC_sum h2Bv hCv h1a h1b h1m h2 h3a h3b h3m h4_br1 hgt'; linarith
      · have h1m := h1M hxb3; have h3m := h3M hyc3; clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hyc3 hyc_l hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv h1a h1b h1m h2 h3a h3b h3m h4_br1 hgt'; linarith
    · have hxb_m2 : xb ≤ (M - 2) * (xb - 2) + 2 := by
        have := Nat.mul_le_mul_right (xb - 2) (show 1 ≤ M - 2 by clear * - hM3; omega); clear * - this hxb2; omega
      have hyc_m2 : yc ≤ (M - 2) * (yc - 2) + 2 := by
        have := Nat.mul_le_mul_right (yc - 2) (show 1 ≤ M - 2 by clear * - hM3; omega); clear * - this hyc2; omega
      have h1a : ebi ≤ c₁ := by clear * - h1; omega
      have h1b : ebi + 2 * xb ≤ c₁ + 5 := by clear * - h1 hxb_m2 hxb2; omega
      have h3a : eci ≤ b₁ := by clear * - h3; omega
      have h3b : eci + 2 * yc ≤ b₁ + 5 := by clear * - h3 hyc_m2 hyc2; omega
      have h1M : 3 ≤ xb → ebi + M + 2 * xb ≤ c₁ + 8 := fun hxb3 => by
        have hmul : (M - 2) + (xb - 3) ≤ (M - 2) * (xb - 2) := by
          have hm1 : 1 * (xb - 3) ≤ (M - 2) * (xb - 3) := Nat.mul_le_mul_right (xb - 3) (by clear * - hM3; omega)
          have heq : (M - 2) * (xb - 2) = (M - 2) + (M - 2) * (xb - 3) := by
            conv_lhs => rw [show xb - 2 = 1 + (xb - 3) by clear * - hxb3; omega, Nat.mul_add, mul_one]
          clear * - hm1 heq; omega
        clear * - h1 hmul hxb3 hM3; omega
      have h3M : 3 ≤ yc → eci + M + 2 * yc ≤ b₁ + 8 := fun hyc3 => by
        have hmul : (M - 2) + (yc - 3) ≤ (M - 2) * (yc - 2) := by
          have hm1 : 1 * (yc - 3) ≤ (M - 2) * (yc - 3) := Nat.mul_le_mul_right (yc - 3) (by clear * - hM3; omega)
          have heq : (M - 2) * (yc - 2) = (M - 2) + (M - 2) * (yc - 3) := by
            conv_lhs => rw [show yc - 2 = 1 + (yc - 3) by clear * - hyc3; omega, Nat.mul_add, mul_one]
          clear * - hm1 heq; omega
        clear * - h3 hmul hyc3 hM3; omega
      rcases hxb_case with hxb_e | ⟨hxb3, hxb_l⟩ <;> rcases hyc_case with hyc_e | ⟨hyc3, hyc_l⟩ <;> rcases hCic_str with hCic_lb | hCv_lt
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hyc_e hDb_bud hCic_lb hC_sum h2Bv hCv h1a h1b h2 h3a h3b h4_br2 hgt'; linarith
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hyc_e hDb_bud hCic_lb hC_sum h2Bv hCv_lt h1a h1b h2 h3a h3b h4_br2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hyc_e hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_lt h1a h1b h2 h3a h3b h4_br2 hgt'; linarith
      · have h3m := h3M hyc3; clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hyc3 hyc_l hDb_bud hCic_lb hC_sum h2Bv hCv h1a h1b h2 h3a h3b h3m h4_br2 hgt'; linarith
      · have h3m := h3M hyc3
        rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hyc3 hyc_l hDb_bud hCic_lb hC_sum h2Bv hCv_lt h1a h1b h2 h3a h3b h3m h4_br2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hyc3 hyc_l hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_lt h1a h1b h2 h3a h3b h3m h4_br2 hgt'; linarith
      · have h1m := h1M hxb3; clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hyc_e hDb_bud hCic_lb hC_sum h2Bv hCv h1a h1b h1m h2 h3a h3b h4_br2 hgt'; linarith
      · have h1m := h1M hxb3
        rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hyc_e hDb_bud hCic_lb hC_sum h2Bv hCv_lt h1a h1b h1m h2 h3a h3b h4_br2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hyc_e hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_lt h1a h1b h1m h2 h3a h3b h4_br2 hgt'; linarith
      · have h1m := h1M hxb3; have h3m := h3M hyc3; clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hyc3 hyc_l hDb_bud hCic_lb hC_sum h2Bv hCv h1a h1b h1m h2 h3a h3b h3m h4_br2 hgt'; linarith
      · have h1m := h1M hxb3; have h3m := h3M hyc3
        rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hyc3 hyc_l hDb_bud hCic_lb hC_sum h2Bv hCv_lt h1a h1b h1m h2 h3a h3b h3m h4_br2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hyc3 hyc_l hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_lt h1a h1b h1m h2 h3a h3b h3m h4_br2 hgt'; linarith
  · have hW_b : (ebi ≤ c₁ ∧ 2 * ebi ≤ 1 + sr + c₁ + yc) ∨ 2 * ebi ≤ b₁ + c₁ + 2 := by
      rcases hW with ⟨h0, _, _⟩ | ⟨_, h1, h2⟩ | h2b | ⟨h1, h2, _, _⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (by clear * - h2b hec0; omega)
      · exact Or.inl ⟨by clear * - h1; omega, by clear * - h2; omega⟩
    rcases hW_b with ⟨hWb1, hWb2⟩ | hWb2b
    · rcases hCv_ex with h2Cv | hM2
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_eq2 hDb_bud hCic_lb hC_sum h2Bv hCv_dm h2Cv hec0 hWb1 hWb2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_eq2 hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_dm h2Cv hec0 hWb1 hWb2 hgt'; linarith
      · have hM2' : ebi + M ≤ c₁ + sr + 2 := by clear * - hM2 hM3; omega
        rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_eq2 hDb_bud hCic_lb hC_sum h2Bv hCv_dm hM2' hec0 hWb1 hWb2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_eq2 hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_dm hM2' hec0 hWb1 hWb2 hgt'; linarith
    · rcases hCv_ex with h2Cv | hM2
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hCic_lb hC_sum h2Bv hCv_dm h2Cv hec0 hWb2b hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_dm h2Cv hec0 hWb2b hgt'; linarith
      · have hM2' : ebi + M ≤ c₁ + sr + 2 := by clear * - hM2 hM3; omega
        rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hDb_bud hCic_lb hC_sum h2Bv hCv_dm hM2' hec0 hWb2b hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_dm hM2' hec0 hWb2b hgt'; linarith
  · have hW_b : (ebi ≤ c₁ ∧ 2 * ebi ≤ 1 + sr + c₁ + yc) ∨ 2 * ebi ≤ b₁ + c₁ + 2 := by
      rcases hW with ⟨h0, _, _⟩ | ⟨_, h1, h2⟩ | h2b | ⟨h1, h2, _, _⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (by clear * - h2b hec0; omega)
      · exact Or.inl ⟨by clear * - h1; omega, by clear * - h2; omega⟩
    rcases hW_b with ⟨hWb1, hWb2⟩ | hWb2b
    · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_eq2 hDb_bud hCic_lb hC_sum h2Bv hCv_2 hec0 hWb1 hWb2 hgt'; linarith
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_eq2 hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_2 hec0 hWb1 hWb2 hgt'; linarith
    · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hCic_lb hC_sum h2Bv hCv_2 hec0 hWb2b hgt'; linarith
      · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hDm_Dc hBv_Dm hC_sum h2Bv hCv_2 hec0 hWb2b hgt'; linarith


private lemma s5_dmge3_bc_both_cost_le_t2 {M sr b₁ c₁ xb yc Dm Db Dc Bv Cv C_ic ebi eci R : ℕ}
    (hM3 : 3 ≤ M) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (hR : M + 2 * Db + 2 * Dc + 2 * b₁ + 2 * c₁ ≤ 3 * R + 1)
    (hCap' : 3 * Dm ≤ b₁ + c₁ + Db + Dc + 2)
    (hsrc : sr + 3 ≤ M + c₁) (_hsrb : sr + 3 ≤ M + b₁)
    (hxb_case : xb = 2 ∨ (3 ≤ xb ∧ M + 3 * xb ≤ 10 + sr + c₁))
    (hDb_bud : 3 + sr + Db ≤ M + b₁)
    (hC_or_B : Dm + 1 ≤ C_ic ∨ (Dm ≤ Dc ∧ Bv + Dm ≤ Db + 2)) (hC_sum : C_ic + Cv ≤ Dc)
    (hBv3 : Bv + 1 ≤ Db) (hBv_c : 2 * Bv ≤ Db ∨ (ebi = 0 ∧ xb = 2 ∧ 2 * Bv ≤ Db + 1))
    (hCv_c : Cv ≤ C_ic ∨ (eci = 0 ∧ yc = 2 ∧ (Cv ≤ C_ic + Dm ∨ 2 * Cv + Dm ≤ Dc + 1)))
    (hW :
      (ebi = 0 ∧ eci ≤ b₁ ∧ 2 * eci ≤ 1 + sr + b₁ + xb) ∨
      (eci = 0 ∧ ebi ≤ c₁ ∧ 2 * ebi ≤ c₁ + sr) ∨
      (0 < ebi ∧ 0 < eci ∧ 2 * (ebi + eci) ≤ b₁ + c₁ + 2) ∨
      (2 * ebi + sr ≤ c₁ ∧ 2 * eci + sr ≤ b₁ + 1)) :
    1 + (Bv + Cv) + (ebi + eci) ≤ R := by
  by_contra hgt
  have hgt' : R + 1 ≤ 1 + (Bv + Cv) + (ebi + eci) := by clear * - hgt; omega
  by_cases heb0 : ebi = 0
  · by_cases hec0 : eci = 0
    · have h2Bv_ub : 2 * Bv ≤ Db + 1 := by rcases hBv_c with h | ⟨_, _, h⟩ <;> omega
      rcases hCv_c with hCv_le | ⟨_, _, hCv_d2 | hCv_2⟩
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hCic_lb hC_sum hBv3 h2Bv_ub hCv_le heb0 hec0 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hDm_Dc hBv_Dm hC_sum hBv3 h2Bv_ub hCv_le heb0 hec0 hgt'; linarith
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hCic_lb hC_sum hBv3 h2Bv_ub hCv_d2 heb0 hec0 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hDm_Dc hBv_Dm hC_sum hBv3 h2Bv_ub hCv_d2 heb0 hec0 hgt'; linarith
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hCic_lb hC_sum hBv3 h2Bv_ub hCv_2 heb0 hec0 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hDm_Dc hBv_Dm hC_sum hBv3 h2Bv_ub hCv_2 heb0 hec0 hgt'; linarith
    · have hCv_le : Cv ≤ C_ic := hCv_c.resolve_right (fun ⟨h0, _, _⟩ => hec0 h0)
      have hW_c : eci ≤ b₁ ∧ 2 * eci ≤ 1 + sr + b₁ + xb := by
        rcases hW with ⟨_, h2, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h4⟩
        · exact ⟨h2, h3⟩
        · exact (hec0 h1).elim
        · exfalso; clear * - h1 heb0; omega
        · exact ⟨by clear * - h4; omega, by clear * - h4; omega⟩
      rcases hW_c with ⟨hWc1, hWc2⟩
      rcases hBv_c with h2Bv | ⟨_, hxb_eq2, h2Bv⟩
      · rcases hxb_case with hxb_e | ⟨hxb3, hxb_l⟩ <;> rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hDb_bud hCic_lb hC_sum hBv3 h2Bv hCv_le heb0 hWc1 hWc2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_e hDb_bud hDm_Dc hBv_Dm hC_sum hBv3 h2Bv hCv_le heb0 hWc1 hWc2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hDb_bud hCic_lb hC_sum hBv3 h2Bv hCv_le heb0 hWc1 hWc2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb3 hxb_l hDb_bud hDm_Dc hBv_Dm hC_sum hBv3 h2Bv hCv_le heb0 hWc1 hWc2 hgt'; linarith
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_eq2 hDb_bud hCic_lb hC_sum hBv3 h2Bv hCv_le heb0 hWc1 hWc2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hxb_eq2 hDb_bud hDm_Dc hBv_Dm hC_sum hBv3 h2Bv hCv_le heb0 hWc1 hWc2 hgt'; linarith
  · have h2Bv : 2 * Bv ≤ Db := hBv_c.resolve_right (fun ⟨h0, _, _⟩ => heb0 h0)
    by_cases hec0 : eci = 0
    · have hW_b : ebi ≤ c₁ ∧ 2 * ebi ≤ c₁ + sr := by
        rcases hW with ⟨h1, _, _⟩ | ⟨_, h2, h3⟩ | ⟨_, h1, _⟩ | ⟨h1, _⟩
        · exact (heb0 h1).elim
        · exact ⟨h2, h3⟩
        · exfalso; clear * - h1 hec0; omega
        · exact ⟨by clear * - h1; omega, by clear * - h1; omega⟩
      rcases hW_b with ⟨hWb1, hWb2⟩
      rcases hCv_c with hCv_le | ⟨_, hyc_eq2, hCv_d2 | hCv_2⟩
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hDb_bud hCic_lb hC_sum hBv3 h2Bv hCv_le hec0 hWb1 hWb2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hDb_bud hDm_Dc hBv_Dm hC_sum hBv3 h2Bv hCv_le hec0 hWb1 hWb2 hgt'; linarith
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_eq2 hDb_bud hCic_lb hC_sum hBv3 h2Bv hCv_d2 hec0 hWb1 hWb2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_eq2 hDb_bud hDm_Dc hBv_Dm hC_sum hBv3 h2Bv hCv_d2 hec0 hWb1 hWb2 hgt'; linarith
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_eq2 hDb_bud hCic_lb hC_sum hBv3 h2Bv hCv_2 hec0 hWb1 hWb2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hsrc hyc_eq2 hDb_bud hDm_Dc hBv_Dm hC_sum hBv3 h2Bv hCv_2 hec0 hWb1 hWb2 hgt'; linarith
    · have hCv_le : Cv ≤ C_ic := hCv_c.resolve_right (fun ⟨h0, _, _⟩ => hec0 h0)
      rcases hW with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h2both⟩ | ⟨h1, h2⟩
      · exact (heb0 h1).elim
      · exact (hec0 h1).elim
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hCic_lb hC_sum hBv3 h2Bv hCv_le h2both hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hDm_Dc hBv_Dm hC_sum hBv3 h2Bv hCv_le h2both hgt'; linarith
      · rcases hC_or_B with hCic_lb | ⟨hDm_Dc, hBv_Dm⟩
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hCic_lb hC_sum hBv3 h2Bv hCv_le h1 h2 hgt'; linarith
        · clear * - hM3 hb1 hc1 hDm3 hR hCap' hDb_bud hDm_Dc hBv_Dm hC_sum hBv3 h2Bv hCv_le h1 h2 hgt'; linarith


private lemma s5_dmge3_bc_both_cost_le {M p q t sr b₁ c₁ xb yc Dm Db Dc Bv Cv C_ic ebi eci : ℕ}
    (hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (hsum_f : p + q + t = (2 * M + 1) + Db + Dc + b₁ + c₁)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + Db + Dc)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) (hxb2 : 2 ≤ xb) (hyc2 : 2 ≤ yc)
    (hxb_sum : M * (xb - 2) ≤ 1 + sr + c₁) (hyc_sum : M * (yc - 2) ≤ 1 + sr + b₁)
    (hDb_bud : 3 + sr + Db ≤ M + b₁)
    (hCic_or_B : Dm + 1 ≤ C_ic ∨ (Dm ≤ Dc ∧ Bv + (Dm - 2) ≤ Db)) (hC_sum : C_ic + Cv ≤ Dc)
    (hslot :
      (2 * Bv + 1 ≤ Db ∧
        (Cv ≤ C_ic ∨ (eci = 0 ∧ yc = 2 ∧ (Cv ≤ C_ic + Dm ∨ 2 * Cv + Dm ≤ Dc + 1) ∧ (2 * Cv ≤ Dc ∨ ebi + (M - 2) ≤ c₁ + sr))) ∧
        ((ebi = 0 ∧ eci ≤ b₁ ∧ (2 * eci ≤ 1 + sr + b₁ ∨ (2 * eci ≤ 1 + sr + b₁ + xb ∧ (Dm + 1 ≤ C_ic ∨ Cv + 1 ≤ C_ic)))) ∨
         (eci = 0 ∧ ebi ≤ c₁ ∧ 2 * ebi ≤ 1 + sr + c₁ + yc) ∨
         (2 * (ebi + eci) ≤ b₁ + c₁ + 2) ∨
         (ebi + (xb - 3) + (M - 2) * (xb - 2) ≤ c₁ ∧ 2 * ebi + sr ≤ c₁ + yc + 1 ∧
          eci + (yc - 3) + (M - 2) * (yc - 2) ≤ b₁ ∧
          (2 * eci + sr ≤ b₁ + 1 ∨ (2 * eci + sr ≤ b₁ + xb + 1 ∧ (Dm + 1 ≤ C_ic ∨ Cv + 1 ≤ C_ic)))))) ∨
      ((Bv + 1 ≤ Db ∧ ((2 * Bv ≤ Db) ∨ (ebi = 0 ∧ xb = 2 ∧ 2 * Bv ≤ Db + 1))) ∧
        (Cv ≤ C_ic ∨ (eci = 0 ∧ yc = 2 ∧ (Cv ≤ C_ic + Dm ∨ 2 * Cv + Dm ≤ Dc + 1))) ∧
        ((ebi = 0 ∧ eci ≤ b₁ ∧ 2 * eci ≤ 1 + sr + b₁ + xb) ∨
         (eci = 0 ∧ ebi ≤ c₁ ∧ 2 * ebi ≤ c₁ + sr) ∨
         (0 < ebi ∧ 0 < eci ∧ 2 * (ebi + eci) ≤ b₁ + c₁ + 2) ∨
         (2 * ebi + sr ≤ c₁ ∧ 2 * eci + sr ≤ b₁ + 1)))) :
    1 + (Bv + Cv) + (ebi + eci) ≤ (t - M) + q - 1 := by
  have hR_lb : M + 2 * Db + 2 * Dc + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1 := by
    clear * - hM3 hpq hq3 hqt hMt1 hsum_f; omega
  have hCap' : 3 * Dm ≤ b₁ + c₁ + Db + Dc + 2 := by clear * - hCap_df hDm3; omega
  have hxb_case : xb = 2 ∨ (3 ≤ xb ∧ M + 3 * xb ≤ 10 + sr + c₁) := by
    by_cases h2 : xb = 2
    · exact Or.inl h2
    · right
      have h1 : 3 ≤ xb := by clear * - hxb2 h2; omega
      have hmul : M + 3 * (xb - 3) ≤ M * (xb - 2) := by
        have hm3 : 3 * (xb - 3) ≤ M * (xb - 3) := Nat.mul_le_mul_right (xb - 3) hM3
        have heq : M * (xb - 2) = M + M * (xb - 3) := by
          conv_lhs => rw [show xb - 2 = 1 + (xb - 3) by clear * - h1; omega, Nat.mul_add, mul_one]
        clear * - hm3 heq; omega
      exact ⟨h1, by clear * - hmul hxb_sum h1; omega⟩
  have hyc_case : yc = 2 ∨ (3 ≤ yc ∧ M + 3 * yc ≤ 10 + sr + b₁) := by
    by_cases h2 : yc = 2
    · exact Or.inl h2
    · right
      have h1 : 3 ≤ yc := by clear * - hyc2 h2; omega
      have hmul : M + 3 * (yc - 3) ≤ M * (yc - 2) := by
        have hm3 : 3 * (yc - 3) ≤ M * (yc - 3) := Nat.mul_le_mul_right (yc - 3) hM3
        have heq : M * (yc - 2) = M + M * (yc - 3) := by
          conv_lhs => rw [show yc - 2 = 1 + (yc - 3) by clear * - h1; omega, Nat.mul_add, mul_one]
        clear * - hm3 heq; omega
      exact ⟨h1, by clear * - hmul hyc_sum h1; omega⟩
  have hC_or_B : Dm + 1 ≤ C_ic ∨ (Dm ≤ Dc ∧ Bv + Dm ≤ Db + 2) :=
    hCic_or_B.imp id (fun ⟨h1, h2⟩ => ⟨h1, by clear * - h2 hDm3; omega⟩)
  rcases hslot with ⟨h2Bv, hCv_c, hW⟩ | ⟨⟨hBv3, hBv_c⟩, hCv_c, hW⟩
  · exact s5_dmge3_bc_both_cost_le_t1 hM3 hb1 hc1 hDm3 hR_lb hCap' hsrc hsrb hxb2 hyc2 hxb_case hyc_case hDb_bud hC_or_B hC_sum h2Bv hCv_c hW
  · exact s5_dmge3_bc_both_cost_le_t2 hM3 hb1 hc1 hDm3 hR_lb hCap' hsrc hsrb hxb_case hDb_bud hC_or_B hC_sum hBv3 hBv_c hCv_c hW



private lemma s5_F3A_dmge3_close_alloc_bge3_shift {M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (_hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF b_cur + s5ItemsDF c_in)
    (hDm_ex : Dm ≤ s5ItemsDF c_in)
    (hub_b : 3 + sr + s5ItemsDF b_cur ≤ M + b₁)
    (d_int eb_int ec_int : List ℕ) (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hd_tot : d_00 + d_start + d_end + d_int.sum = sr)
    (hds_z : d_start = 0) (hde_z : d_end = 0) (js je : Fin (M - 1))
    (hpt0 : ∀ i (hi : i < M - 1),
      2 + d_int[i]'(hdil.symm ▸ hi) + eb_int[i]'(hebl.symm ▸ hi) = (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
      2 + d_int[i]'(hdil.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(s5_succ_lt hclen hi)).deg)
    (heb_tot : eb0 + eb_int.sum = c₁) (hec_tot : ec0 + ec_int.sum = b₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (u0 : Fin (M - 1))
    (hu0_uniq : ∀ v : Fin (M - 1), v ≠ u0 →
      eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0)
    (heb_u0 : eb_int[u0.val]'(hebl.symm ▸ u0.isLt) = c₁)
    (hec_u0 : ec_int[u0.val]'(hecl.symm ▸ u0.isLt) = b₁)
    (hb_ge3 : ∀ it ∈ b_cur, 3 ≤ it.deg) (hE3 : 3 ≤ b₁ + c₁)
    (hCu3_dom : ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
      (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) :
    ∃ (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      d_00 + d_start + d_end + di'.sum = sr ∧
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je.val then d_end else 0) + ebi'[i]'(hebl'.symm ▸ hi) =
          (b_cur[i + 1]'(s5_lt_succ_len hblen hi)).deg ∧
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js.val then d_start else 0) + eci'[i]'(hecl'.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) ∧
      eb0 + ebi'.sum = c₁ ∧ ec0 + eci'.sum = b₁ ∧
      (∀ w : Fin (M - 1), 1 + ((b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF) +
        (ebi'[w.val]'(hebl'.symm ▸ w.isLt) + eci'[w.val]'(hecl'.symm ▸ w.isLt)) ≤ (t - M) + q - 1) ∧
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ ebi'[u1.val]'(hebl'.symm ▸ u1.isLt) + eci'[u1.val]'(hecl'.symm ▸ u1.isLt) ∧
        1 ≤ ebi'[u2.val]'(hebl'.symm ▸ u2.isLt) + eci'[u2.val]'(hecl'.symm ▸ u2.isLt) := by
  have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
      (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
    intro L; induction L with
    | nil => intro _ h; simp at h
    | cons a r ih =>
      intro idx hidx val; cases idx with
      | zero => simp; clear * - ; omega
      | succ k => have h := ih k (by simp at hidx; clear * - hidx; omega) val; simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
  have hsum0_v : ∀ (L : List S5Item) (hL : L.length = M) (v : Fin (M - 1)),
      (L[0]'(s5_lt0_len hL hM3)).dF + (L[v.val + 1]'(s5_lt_succ_len hL v.isLt)).dF ≤ s5ItemsDF L := fun L hL v => by
    cases L with
    | nil => simp at hL; omega
    | cons a tl =>
      simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := v.val) (by simp at hL; clear * - hL v; omega))); omega
  have hdi_pos : ∀ v : Fin (M - 1), v ≠ u0 → 1 ≤ d_int[v.val]'(hdil.symm ▸ v.isLt) := fun v hv => by
    have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv
    have h3 := hb_ge3 _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega))
    clear * - h hz h3; omega
  let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
  have hv_ne : v ≠ u0 := fun h => by
    have := congrArg Fin.val h; dsimp only [v] at this
    split_ifs at this with h0 <;> (dsimp only at this; clear * - this h0; omega)
  have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
  have hv_di1 : 1 ≤ d_int[v.val]'(hdil.symm ▸ v.isLt) := hdi_pos v hv_ne
  set di' := (d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)).set v.val (d_int[v.val]'(hdil.symm ▸ v.isLt) - 1)
  set ebi' := (eb_int.set u0.val (c₁ - 1)).set v.val 1
  set eci' := (ec_int.set u0.val (b₁ - 1)).set v.val 1
  have hdi'_l : di'.length = M - 1 := by simp [di', hdil]
  have hebi'_l : ebi'.length = M - 1 := by simp [ebi', hebl]
  have heci'_l : eci'.length = M - 1 := by simp [eci', hecl]
  have hdi'_s : di'.sum = d_int.sum := by
    have h1 := hsum_set d_int u0.val (by clear * - u0 hdil; omega) (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)
    have h2 := hsum_set (d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1)) v.val (by simp [hdil])
      (d_int[v.val]'(hdil.symm ▸ v.isLt) - 1)
    have hg : (d_int.set u0.val (d_int[u0.val]'(hdil.symm ▸ u0.isLt) + 1))[v.val]'(by simp [hdil]) =
        d_int[v.val]'(hdil.symm ▸ v.isLt) := by rw [List.getElem_set_ne (Ne.symm hne_val)]
    rw [hg] at h2; dsimp only [di']; clear * - h1 h2 hv_di1; omega
  have hebi'_s : eb0 + ebi'.sum = c₁ := by
    have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) (c₁ - 1)
    have h2 := hsum_set (eb_int.set u0.val (c₁ - 1)) v.val (by simp [hebl]) 1
    have hg : (eb_int.set u0.val (c₁ - 1))[v.val]'(by simp [hebl]) = 0 := by
      rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
    rw [hg] at h2; dsimp only [ebi']; clear * - h1 h2 heb_tot heb_u0 hc1; omega
  have heci'_s : ec0 + eci'.sum = b₁ := by
    have h1 := hsum_set ec_int u0.val (by clear * - u0 hecl; omega) (b₁ - 1)
    have h2 := hsum_set (ec_int.set u0.val (b₁ - 1)) v.val (by simp [hecl]) 1
    have hg : (ec_int.set u0.val (b₁ - 1))[v.val]'(by simp [hecl]) = 0 := by
      rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
    rw [hg] at h2; dsimp only [eci']; clear * - h1 h2 hec_tot hec_u0 hb1; omega
  refine ⟨di', ebi', eci', hdi'_l, hebi'_l, heci'_l, by clear * - hd_tot hdi'_s; omega, fun i hi => ?_, hebi'_s, heci'_s, fun w => ?_,
    u0, v, hv_ne.symm, by simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]; clear * - hE3 hb1 hc1; omega,
    by simp only [ebi', eci', List.getElem_set_self]; clear * - ; omega⟩
  · have h := hpt0 i hi; simp only [hds_z, hde_z, ite_self, add_zero]
    by_cases hiu : i = u0.val
    · subst hiu; simp only [di', ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
      clear * - h heb_u0 hec_u0 hb1 hc1; omega
    · by_cases hiv : i = v.val
      · subst hiv; have hvz := hu0_uniq v hv_ne
        simp only [di', ebi', eci', List.getElem_set_self]; clear * - h hvz hv_di1; omega
      · simp only [di', ebi', eci', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]; exact h
  · by_cases hwu : w = u0
    · subst w; simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
      have h := hcost_leB u0; clear * - h heb_u0 hec_u0 hb1 hc1; omega
    · by_cases hwv : w = v
      · subst w; simp only [ebi', eci', List.getElem_set_self]
        have hB0_v := hsum0_v b_cur hblen v
        have hC0_v := hsum0_v c_in hclen v
        have hcv_3 : 3 ≤ (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg := by
          have h := hpt0 v.val v.isLt; clear * - h hv_di1; omega
        have hC_le := hCu3_dom v hcv_3
        have hsr_ge : M - 2 ≤ sr := by
          have hdis : M - 2 ≤ d_int.sum := by
            have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil.symm ▸ k.isLt)) := by
              apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
            rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
            have hle : M - 2 ≤ ∑ k ∈ Finset.univ.erase u0, d_int[k.val]'(hdil.symm ▸ k.isLt) := by
              calc M - 2 = ∑ _ ∈ Finset.univ.erase u0, 1 := by
                    clear * - hM3; simp [Finset.card_erase_of_mem (Finset.mem_univ u0)]; omega
                _ ≤ _ := Finset.sum_le_sum (fun k hk => hdi_pos k (Finset.ne_of_mem_erase hk))
            clear * - hle; omega
          clear * - hd_tot hdis; omega
        clear * - hM3 hpq hq3 hqt hMt1 hb1 hc1 hE3 hDm3 hsum_f hDm_ex hub_b hsr_ge hB0_v hC0_v hC_le; omega
      · have hne1 : w.val ≠ u0.val := fun h => hwu (Fin.ext h)
        have hne2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
        simp only [ebi', eci', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
        exact hcost_leB w


private lemma s5_F3A_dmge3_br1_both3 {M p q t sr b₁ c₁ Dm d00 ds de eb0 ec0 : ℕ} {P : Prop}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (js je : Fin (M - 1)) (di ebi eci : List ℕ)
    (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hdt : d00 + ds + de + di.sum = sr)
    (hb0e : 3 + d00 + ds + eb0 = (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc0e : 3 + d00 + de + ec0 = (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) =
        (bf[i + 1]'(s5_succ_lt hbfl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) =
        (cf[i + 1]'(s5_succ_lt hcfl hi)).deg)
    (hebt : eb0 + ebi.sum = c₁) (hect : ec0 + eci.sum = b₁)
    (hxor : 0 < d00 + ds + de → ∀ i (hi : i < M - 1),
      ebi[i]'(hebl.symm ▸ hi) = 0 ∨ eci[i]'(hecl.symm ▸ hi) = 0)
    (hdom_d00 : 0 < d00 → ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0)
    (hW_le2 : ∀ i (hi : i < M - 1), ebi[i]'(hebl.symm ▸ hi) + eci[i]'(hecl.symm ▸ hi) ≤ eb0 + ec0 + 2)
    (u : Fin (M - 1))
    (hu_gt : (t - M) + q - 1 < 1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) +
      (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)))
    (hB_le : (bf[0]'(s5_lt0_len hbfl hM3)).dF + (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ s5ItemsDF bf)
    (hC_le : (cf[0]'(s5_lt0_len hcfl hM3)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ s5ItemsDF cf)
    (hR_lb : M + 2 * s5ItemsDF bf + 2 * s5ItemsDF cf + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1)
    (hWu_le : 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2)
    (hDm_B0_C0 : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨ Dm ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF)
    (hbu3 : 3 ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg)
    (hcu3 : 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg)
    (_hCu_ub : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm)
    (hrun_b : 3 ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg →
      (bf[0]'(s5_lt0_len hbfl hM3)).dF < (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF →
      (∀ d00' ds' de' eb0' ec0' (ebi' eci' : List ℕ) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
        d00' + ds' + de' ≤ sr →
        3 + d00' + de' + ec0' = (cf[0]'(s5_lt0_len hcfl hM3)).deg →
        2 + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg →
        eb0' + ebi'.sum = c₁ → ec0' + eci'.sum = b₁ →
        (0 < d00' + ds' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
        3 + d00' + ds' + eb0' = (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg →
        2 + ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg →
        1 + ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) +
          (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ (t - M) + q - 1) → P)
    (hrun_c : 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg →
      (cf[0]'(s5_lt0_len hcfl hM3)).dF ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF →
      (∀ d00'' ds'' de'' eb0'' ec0'' (ebi'' eci'' : List ℕ) (hebl'' : ebi''.length = M - 1) (hecl'' : eci''.length = M - 1),
        d00'' + ds'' + de'' ≤ sr →
        3 + d00'' + ds'' + eb0'' = (bf[0]'(s5_lt0_len hbfl hM3)).deg →
        2 + ebi''[u.val]'(by clear * - u hebl''; omega) ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg →
        eb0'' + ebi''.sum = c₁ → ec0'' + eci''.sum = b₁ →
        (0 < d00'' + ds'' + de'' → ebi''[u.val]'(by clear * - u hebl''; omega) = 0 ∨ eci''[u.val]'(by clear * - u hecl''; omega) = 0) →
        3 + d00'' + de'' + ec0'' = (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg →
        2 + eci''[u.val]'(by clear * - u hecl''; omega) ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg →
        1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).dF) +
          (ebi''[u.val]'(by clear * - u hebl''; omega) + eci''[u.val]'(by clear * - u hecl''; omega)) ≤ (t - M) + q - 1) → P) : P := by
  let Bu := (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF; let B0 := (bf[0]'(s5_lt0_len hbfl hM3)).dF
  let Cu := (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF; let C0 := (cf[0]'(s5_lt0_len hcfl hM3)).dF
  have hWb_max : ∀ d00' ds' de' eb0' ec0' (ebi' eci' : List ℕ)
      (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1), d00' + ds' + de' ≤ sr →
      3 + d00' + de' + ec0' = (cf[0]'(s5_lt0_len hcfl hM3)).deg →
      2 + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg →
      eb0' + ebi'.sum = c₁ → ec0' + eci'.sum = b₁ →
      (0 < d00' + ds' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
      2 * (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2) := by
    intro d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u'
    have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (by clear * - u hebl'; omega))
    have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega))
    have hc_le := hc_dom _ (List.getElem_mem (n := u.val + 1) (by clear * - u hcfl; omega))
    by_cases hdp : 0 < d00' + ds' + de'
    · rcases hxor_u' hdp with hz | hz
      · apply le_max_of_le_right; clear * - hz hcle hsr_le hc0e' hpt_c hc_le hect' hsrc hM3; omega
      · apply le_max_of_le_left; clear * - hz hble hebt'; omega
    · apply le_max_of_le_left; clear * - hdp hble hcle hc0e' hpt_c hc_le hebt' hect'; omega
  have hWc_max : ∀ d00'' ds'' de'' eb0'' ec0'' (ebi'' eci'' : List ℕ)
      (hebl'' : ebi''.length = M - 1) (hecl'' : eci''.length = M - 1), d00'' + ds'' + de'' ≤ sr →
      3 + d00'' + ds'' + eb0'' = (bf[0]'(s5_lt0_len hbfl hM3)).deg →
      2 + ebi''[u.val]'(by clear * - u hebl''; omega) ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg →
      eb0'' + ebi''.sum = c₁ → ec0'' + eci''.sum = b₁ →
      (0 < d00'' + ds'' + de'' → ebi''[u.val]'(by clear * - u hebl''; omega) = 0 ∨ eci''[u.val]'(by clear * - u hecl''; omega) = 0) →
      2 * (ebi''[u.val]'(by clear * - u hebl''; omega) + eci''[u.val]'(by clear * - u hecl''; omega)) ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2) := by
    intro d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u''
    have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := u.val) (by clear * - u hebl''; omega))
    have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (by clear * - u hecl''; omega))
    have hb_le := hb_dom _ (List.getElem_mem (n := u.val + 1) (by clear * - u hbfl; omega))
    by_cases hdp : 0 < d00'' + ds'' + de''
    · rcases hxor_u'' hdp with hz | hz
      · apply le_max_of_le_left; clear * - hz hcle hect''; omega
      · apply le_max_of_le_right; clear * - hz hble hsr_le hb0e'' hpt_b hb_le hebt'' hsrb hM3; omega
    · apply le_max_of_le_left; clear * - hdp hble hcle hb0e'' hpt_b hb_le hebt'' hect''; omega
  by_cases hBu_le : Bu ≤ B0
  · have hCu_gt : C0 < Cu := by
      clear * - hu_gt hWu_le hBu_le hB_le hC_le hDm_ex hDm3 hR_lb hM3 hb1 hc1; omega
    exact hrun_c hcu3 (by clear * - hCu_gt; omega) (fun d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u'' _ _ => by
      have hM := hWc_max d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u''
      have hCap' : 3 * Dm ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf + 2 := by clear * - hCap_df hDm3; omega
      have hR' : M + 2 * s5ItemsDF bf + 2 * s5ItemsDF cf + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1 := hR_lb
      rcases le_max_iff.mp hM with hM1 | hM2
      · rcases hDm_B0_C0 with hDmB | hDmC
        · have hDmB' : Dm ≤ B0 + 2 := by clear * - hDmB hDm3; omega
          clear * - hM1 hu_gt hWu_le hBu_le hCu_gt hB_le hCap' hC_le hDm_ex hDmB' hub_b hR' hM3 hb1 hc1 hDm3; linarith
        · clear * - hM1 hu_gt hWu_le hBu_le hCu_gt hB_le hCap' hC_le hDm_ex hDmC hub_b hR' hM3 hb1 hc1 hDm3; linarith
      · have hM2' : 2 * (ebi''[u.val]'(by clear * - u hebl''; omega) + eci''[u.val]'(by clear * - u hecl''; omega)) + 2 ≤ b₁ + c₁ + M := by clear * - hM2 hM3; omega
        clear * - hM2' hu_gt hWu_le hBu_le hCu_gt hB_le hCap' hC_le hDm_ex hub_b hR' hM3 hb1 hc1 hDm3; linarith)
  · have hBu_gt : B0 < Bu := by clear * - hBu_le; omega
    by_cases hCu_lt : Cu < C0
    · exact hrun_b hbu3 hBu_gt (fun d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u' _ _ => by
        have hM := hWb_max d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u'
        have hCap' : 3 * Dm ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf + 2 := by clear * - hCap_df hDm3; omega
        have hR' : M + 2 * s5ItemsDF bf + 2 * s5ItemsDF cf + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1 := hR_lb
        rcases le_max_iff.mp hM with hM1 | hM2
        · clear * - hM1 hu_gt hWu_le hBu_gt hCu_lt hB_le hCap' hC_le hDm_ex hub_b hR' hM3 hb1 hc1 hDm3; linarith
        · have hM2' : 2 * (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) + 2 ≤ b₁ + c₁ + M := by clear * - hM2 hM3; omega
          clear * - hM2' hu_gt hWu_le hBu_gt hCu_lt hB_le hCap' hC_le hDm_ex hub_b hR' hM3 hb1 hc1 hDm3; linarith)
    · have hCu_ge : C0 ≤ Cu := by clear * - hCu_lt; omega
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
      let Wu := ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)
      let Wb_cap := if M = 3 ∧ 2 * Wu = b₁ + c₁ + 2
        then (b₁ + c₁ + 2) / 2 else (max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2)) / 2
      let Wc_cap := if M = 3 ∧ 2 * Wu = b₁ + c₁ + 2
        then (b₁ + c₁ + 2) / 2 else (max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2)) / 2
      have hWb_ub : 2 * Wb_cap ≤ max (2 * c₁ + b₁ + 1) (b₁ + c₁ + M - 2) := by
        dsimp only [Wb_cap]; split_ifs with ht3 <;> (clear * - hb1 hc1; omega)
      have hWc_ub : 2 * Wc_cap ≤ max (2 * b₁ + c₁ + 1) (b₁ + c₁ + M - 2) := by
        dsimp only [Wc_cap]; split_ifs with ht3 <;> (clear * - hb1 hc1; omega)
      have htight_cap : M = 3 → 2 * Wu = b₁ + c₁ + 2 → 2 * Wb_cap ≤ b₁ + c₁ + 2 ∧ 2 * Wc_cap ≤ b₁ + c₁ + 2 := fun h3 htight => by
        dsimp only [Wb_cap, Wc_cap]; rw [if_pos ⟨h3, htight⟩, if_pos ⟨h3, htight⟩]; clear * - ; omega
      have hor := s5_dm2_swap_u_or (D_tot := s5ItemsDF bf + s5ItemsDF cf) (Wu := Wu) (Wb := Wb_cap) (Wc := Wc_cap)
        hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 (by clear * - hsum_f; omega) rfl hB_le hC_le (Or.inl ⟨hu_gt, hWu_le⟩)
        hWb_ub hWc_ub htight_cap
      rcases hor with hb_ok | hc_ok
      · exact hrun_b hbu3 hBu_gt (fun d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u' hb0e' hpt_b => by
          by_cases ht3 : M = 3 ∧ 2 * Wu = b₁ + c₁ + 2
          · have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (by clear * - u hebl'; omega))
            have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := u.val) (by clear * - u hecl'; omega))
            have hdeq := hM3_deg_eq ht3.1 ht3.2
            have h2le : 2 * (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
              by_cases hdp : 0 < d00' + ds' + de'
              · rcases hxor_u' hdp with hz | hz
                · clear * - hz hcle hsr_le hc0e' hpt_c hdeq hect' hsrc ht3; omega
                · clear * - hz hble hsr_le hb0e' hpt_b hdeq hebt' hsrb ht3; omega
              · clear * - hdp hble hcle hb0e' hc0e' hpt_b hpt_c hdeq hebt' hect'; omega
            have hb_ok' := hb_ok; dsimp only [Wb_cap] at hb_ok'; rw [if_pos ht3] at hb_ok'
            clear * - hb_ok' h2le; omega
          · have hM := hWb_max d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' hsr_le hc0e' hpt_c hebt' hect' hxor_u'
            have hb_ok' := hb_ok; dsimp only [Wb_cap] at hb_ok'; rw [if_neg ht3] at hb_ok'
            clear * - hb_ok' hM; omega)
      · exact hrun_c hcu3 hCu_ge (fun d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u'' hc0e'' hpt_c => by
          by_cases ht3 : M = 3 ∧ 2 * Wu = b₁ + c₁ + 2
          · have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := u.val) (by clear * - u hebl''; omega))
            have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (by clear * - u hecl''; omega))
            have hdeq := hM3_deg_eq ht3.1 ht3.2
            have h2le : 2 * (ebi''[u.val]'(by clear * - u hebl''; omega) + eci''[u.val]'(by clear * - u hecl''; omega)) ≤ b₁ + c₁ + 2 := by
              by_cases hdp : 0 < d00'' + ds'' + de''
              · rcases hxor_u'' hdp with hz | hz
                · clear * - hz hcle hsr_le hc0e'' hpt_c hdeq hect'' hsrc ht3; omega
                · clear * - hz hble hsr_le hb0e'' hpt_b hdeq hebt'' hsrb ht3; omega
              · clear * - hdp hble hcle hb0e'' hc0e'' hpt_b hpt_c hdeq hebt'' hect''; omega
            have hc_ok' := hc_ok; dsimp only [Wc_cap] at hc_ok'; rw [if_pos ht3] at hc_ok'
            clear * - hc_ok' h2le; omega
          · have hM := hWc_max d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' hsr_le hb0e'' hpt_b hebt'' hect'' hxor_u''
            have hc_ok' := hc_ok; dsimp only [Wc_cap] at hc_ok'; rw [if_neg ht3] at hc_ok'
            clear * - hc_ok' hM; omega)


private lemma s5_F3A_dmge3_br2_cost_bc {M p q t sr b₁ c₁ Dm xb yc d00' ds' de' eb0' ec0' : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hb2 : ∀ it ∈ bf, 2 ≤ it.deg) (hc2 : ∀ it ∈ cf, 2 ≤ it.deg)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (hb_lb : ∀ it ∈ bf, xb ≤ it.deg) (hc_lb : ∀ it ∈ cf, yc ≤ it.deg)
    (hxb2 : 2 ≤ xb) (hyc2 : 2 ≤ yc)
    (hxb_sum : M * (xb - 2) ≤ 1 + sr + c₁) (hyc_sum : M * (yc - 2) ≤ 1 + sr + b₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 2 →
      2 * (bf[i]'(by clear * - hi hbfl; omega)).dF ≤ s5ItemsDF bf + 1)
    (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (ic : Fin M)
    (hic_max' : ∀ j : Fin M, 3 ≤ (cf[j.val]'(by clear * - j hcfl; omega)).deg →
      (cf[j.val]'(by clear * - j hcfl; omega)).dF ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF)
    (hCic_lb : Dm + 1 ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF)
    (hic_dom_all : ∀ j : Fin M, (cf[j.val]'(by clear * - j hcfl; omega)).dF ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF + Dm ∨
      ((cf[j.val]'(by clear * - j hcfl; omega)).deg = 2 ∧ s5ItemO (cf[j.val]'(by clear * - j hcfl; omega)) = 0 ∧
        2 * (cf[j.val]'(by clear * - j hcfl; omega)).dF + Dm ≤ s5ItemsDF cf + 1))
    (hic_gap : (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).deg + xb)
    (ub uc : Fin (M - 1))
    (hub_gt : (bf[0]'(s5_lt0_len hbfl hM3)).dF < (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF)
    (hub_max' : ∀ w : Fin (M - 1), 3 ≤ (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).deg →
      (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).dF ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF)
    (hub_gap : (bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).deg + yc)
    (b_sw c_sw : List S5Item) (hbswl : b_sw.length = M) (hcswl : c_sw.length = M)
    (hbsw_sub : ∀ it ∈ b_sw, it ∈ bf) (hcsw_sub : ∀ it ∈ c_sw, it ∈ cf)
    (hms_df_c : s5ItemsDF c_sw = s5ItemsDF cf)
    (hbsw0 : b_sw[0]'(s5_lt0_len hbswl hM3) = bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt))
    (hcsw0_eq : c_sw[0]'(s5_lt0_len hcswl hM3) = cf[ic.val]'(by clear * - ic hcfl; omega))
    (hbsw_ub : b_sw[ub.val + 1]'(s5_lt_succ_len hbswl ub.isLt) = bf[0]'(s5_lt0_len hbfl hM3))
    (hcsw_ub : c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt) = cf[0]'(s5_lt0_len hcfl hM3))
    (hsw_uc : ub ≠ uc → b_sw[uc.val + 1]'(s5_lt_succ_len hbswl uc.isLt) = bf[uc.val + 1]'(s5_lt_succ_len hbfl uc.isLt) ∧
      c_sw[uc.val + 1]'(s5_lt_succ_len hcswl uc.isLt) = cf[ub.val + 1]'(s5_lt_succ_len hcfl ub.isLt))
    (hsw_oth : ∀ i (hi : i < M), i ≠ 0 → i ≠ ub.val + 1 → i ≠ uc.val + 1 →
      b_sw[i]'(by clear * - hi hbswl; omega) = bf[i]'(by clear * - hi hbfl; omega) ∧
      c_sw[i]'(by clear * - hi hcswl; omega) = cf[i]'(by clear * - hi hcfl; omega))
    (js' je' : Fin (M - 1)) (di' ebi' eci' : List ℕ)
    (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1)
    (hdt' : d00' + ds' + de' + di'.sum = sr)
    (hb0e' : 3 + d00' + ds' + eb0' = (b_sw[0]'(s5_lt0_len hbswl hM3)).deg)
    (hc0e' : 3 + d00' + de' + ec0' = (c_sw[0]'(s5_lt0_len hcswl hM3)).deg)
    (hpt' : ∀ i (hi : i < M - 1),
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je'.val then de' else 0) + ebi'[i]'(hebl'.symm ▸ hi) =
        (b_sw[i + 1]'(s5_succ_lt hbswl hi)).deg ∧
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js'.val then ds' else 0) + eci'[i]'(hecl'.symm ▸ hi) =
        (c_sw[i + 1]'(s5_succ_lt hcswl hi)).deg)
    (hebt' : eb0' + ebi'.sum = c₁) (hect' : ec0' + eci'.sum = b₁)
    (hxor' : 0 < d00' + ds' + de' → ∀ i (hi : i < M - 1),
      ebi'[i]'(hebl'.symm ▸ hi) = 0 ∨ eci'[i]'(hecl'.symm ▸ hi) = 0)
    (hbal' : ¬ (0 < d00' + ds' + de') → ∀ v : Fin (M - 1),
      ebi'[v.val]'(hebl'.symm ▸ v.isLt) = 0 ∨ eci'[v.val]'(hecl'.symm ▸ v.isLt) = 0 ∨
      (0 < ebi'[v.val]'(hebl'.symm ▸ v.isLt) ∧ 0 < eci'[v.val]'(hecl'.symm ▸ v.isLt) ∧
        2 * (ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt)) ≤ b₁ + c₁ + 2) ∨
      (di'[v.val]'(hdil'.symm ▸ v.isLt) = sr ∧ ∀ w : Fin (M - 1), w ≠ v → di'[w.val]'(hdil'.symm ▸ w.isLt) = 0)) :
    ∀ v : Fin (M - 1),
      1 + ((b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF) +
        (ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt)) ≤ (t - M) + q - 1 := by
  have hsum_dF : ∀ (L : List S5Item) (hL : L.length = M) (i : Fin (M - 1)),
      (L[0]'(s5_lt0_len hL hM3)).dF + (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF ≤ s5ItemsDF L := fun L hL i => by
    cases L with | nil => simp at hL; omega | cons a tl =>
      simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := i.val) (by simp at hL; clear * - hL i; omega))); omega
  have hsum_dF3 : ∀ (L : List S5Item) (hL : L.length = M) (i j k : Fin M), i ≠ j → i ≠ k → j ≠ k →
      (L[i.val]'(by clear * - i hL; omega)).dF + (L[j.val]'(by clear * - j hL; omega)).dF +
        (L[k.val]'(by clear * - k hL; omega)).dF ≤ s5ItemsDF L := fun L hL i j k hij hik hjk => by
    have h1 : (L.map S5Item.dF).sum = ∑ m : Fin M, (L[m.val]'(by clear * - m hL; omega)).dF := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro m hm _; simp
    dsimp only [s5ItemsDF]; rw [h1]
    have hle := Finset.sum_le_sum_of_subset (f := fun m : Fin M => (L[m.val]'(by clear * - m hL; omega)).dF)
      (Finset.subset_univ ({i, j, k} : Finset (Fin M)))
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at hle; clear * - hle; omega
  intro v
  have hptv := hpt' v.val v.isLt
  have hebv_le := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := v.val) (by clear * - v hebl'; omega))
  have hecv_le := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := v.val) (by clear * - v hecl'; omega))
  have hbv_deg_le := hb_dom _ (hbsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hbswl; omega)))
  have hcv_deg_le := hc_dom _ (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega)))
  have hcv_sum : (cf[ic.val]'(by clear * - ic hcfl; omega)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ s5ItemsDF cf := by
    rw [← hms_df_c, ← hcsw0_eq]; exact hsum_dF c_sw hcswl v
  have hxb_b0 : xb ≤ (b_sw[0]'(s5_lt0_len hbswl hM3)).deg := hb_lb _ (hbsw_sub _ (List.getElem_mem _))
  have hyc_c0 : yc ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg := hc_lb _ (hcsw_sub _ (List.getElem_mem _))
  by_cases hvub : v = ub
  · subst v
    have hB_ub := hsum_dF bf hbfl ub
    refine s5_dmge3_bc_both_cost_le hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f hCap_df hsrc hsrb hxb2 hyc2
      hxb_sum hyc_sum hub_b (Or.inl hCic_lb) hcv_sum (Or.inl ⟨by rw [hbsw_ub]; clear * - hub_gt hB_ub; omega,
        Or.inl (by rw [hcsw_ub]; exact hic_max' ⟨0, by clear * - hM3; omega⟩ hcf0), ?_⟩)
    by_cases hdp : 0 < d00' + ds' + de'
    · rcases hxor' hdp ub.val ub.isLt with hz | hz
      · left; rw [hcsw0_eq] at hc0e'
        exact ⟨hz, by clear * - hecv_le hect'; omega, Or.inr ⟨by clear * - hptv hcv_deg_le hic_gap hc0e' hdt' hecv_le hect'; omega, Or.inl hCic_lb⟩⟩
      · right; left; rw [hbsw0] at hb0e'
        exact ⟨hz, by clear * - hebv_le hebt'; omega, by clear * - hptv hbv_deg_le hub_gap hb0e' hdt' hebv_le hebt'; omega⟩
    · rcases hbal' hdp ub with hz | hz | h2both | ⟨hdi_eq, hdi_oth0⟩
      · left; rw [hcsw0_eq] at hc0e'
        exact ⟨hz, by clear * - hecv_le hect'; omega, Or.inr ⟨by clear * - hptv hcv_deg_le hic_gap hc0e' hdt' hecv_le hect'; omega, Or.inl hCic_lb⟩⟩
      · right; left; rw [hbsw0] at hb0e'
        exact ⟨hz, by clear * - hebv_le hebt'; omega, by clear * - hptv hbv_deg_le hub_gap hb0e' hdt' hebv_le hebt'; omega⟩
      · right; right; left; exact h2both.2.2
      · right; right; right
        have hsub_b : ebi'[ub.val]'(hebl'.symm ▸ ub.isLt) + (xb - 3) + (M - 2) * (xb - 2) ≤ c₁ := by
          have hof_e : ebi'.sum = ebi'[ub.val]'(hebl'.symm ▸ ub.isLt) +
              ∑ w ∈ Finset.univ.erase ub, ebi'[w.val]'(hebl'.symm ▸ w.isLt) := by
            have hof : ebi' = List.ofFn (fun w : Fin (M - 1) => ebi'[w.val]'(hebl'.symm ▸ w.isLt)) := by
              apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
            rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ ub)]
          have hlb_sum : (M - 2) * (xb - 2) ≤ ∑ w ∈ Finset.univ.erase ub, ebi'[w.val]'(hebl'.symm ▸ w.isLt) := by
            have hds0' : ds' = 0 := by clear * - hdp; omega
            have hde0' : de' = 0 := by clear * - hdp; omega
            calc (M - 2) * (xb - 2) = ∑ _ ∈ Finset.univ.erase ub, (xb - 2) := by
                  clear * - hM3; simp [Finset.card_erase_of_mem (Finset.mem_univ ub)]; omega
              _ ≤ _ := Finset.sum_le_sum (fun w hw => by
                  have hw' := hpt' w.val w.isLt
                  simp only [hds0', hde0', ite_self, add_zero] at hw'
                  have hdw0 := hdi_oth0 w (Finset.ne_of_mem_erase hw)
                  have hlb := hb_lb _ (hbsw_sub _ (List.getElem_mem (n := w.val + 1) (by clear * - w hbswl; omega)))
                  clear * - hw' hdw0 hlb; omega)
          clear * - hdp hof_e hlb_sum hebt' hb0e' hxb_b0; omega
        have hsub_c : eci'[ub.val]'(hecl'.symm ▸ ub.isLt) + (yc - 3) + (M - 2) * (yc - 2) ≤ b₁ := by
          have hof_e : eci'.sum = eci'[ub.val]'(hecl'.symm ▸ ub.isLt) +
              ∑ w ∈ Finset.univ.erase ub, eci'[w.val]'(hecl'.symm ▸ w.isLt) := by
            have hof : eci' = List.ofFn (fun w : Fin (M - 1) => eci'[w.val]'(hecl'.symm ▸ w.isLt)) := by
              apply List.ext_getElem (by simp [hecl']); intro i hi _; simp
            rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ ub)]
          have hlb_sum : (M - 2) * (yc - 2) ≤ ∑ w ∈ Finset.univ.erase ub, eci'[w.val]'(hecl'.symm ▸ w.isLt) := by
            have hds0' : ds' = 0 := by clear * - hdp; omega
            have hde0' : de' = 0 := by clear * - hdp; omega
            calc (M - 2) * (yc - 2) = ∑ _ ∈ Finset.univ.erase ub, (yc - 2) := by
                  clear * - hM3; simp [Finset.card_erase_of_mem (Finset.mem_univ ub)]; omega
              _ ≤ _ := Finset.sum_le_sum (fun w hw => by
                  have hw' := hpt' w.val w.isLt
                  simp only [hds0', hde0', ite_self, add_zero] at hw'
                  have hdw0 := hdi_oth0 w (Finset.ne_of_mem_erase hw)
                  have hlb := hc_lb _ (hcsw_sub _ (List.getElem_mem (n := w.val + 1) (by clear * - w hcswl; omega)))
                  clear * - hw' hdw0 hlb; omega)
          clear * - hdp hof_e hlb_sum hect' hc0e' hyc_c0; omega
        have hds0' : ds' = 0 := by clear * - hdp; omega
        have hde0' : de' = 0 := by clear * - hdp; omega
        simp only [hds0', hde0', ite_self, add_zero] at hptv
        rw [hbsw0] at hb0e'; rw [hcsw0_eq] at hc0e'
        exact ⟨hsub_b, by clear * - hdp hdi_eq hptv hbv_deg_le hub_gap hb0e' hebv_le hebt'; omega,
          hsub_c, Or.inr ⟨by clear * - hdp hdi_eq hptv hcv_deg_le hic_gap hc0e' hecv_le hect'; omega, Or.inl hCic_lb⟩⟩
  · have hne_val : v.val ≠ ub.val := fun h => hvub (Fin.ext h)
    have hbv_eq : b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt) = bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt) := by
      by_cases hvuc : v = uc
      · subst v; exact (hsw_uc (Ne.symm hvub)).1
      · exact (hsw_oth (v.val + 1) (by clear * - v; omega) (by omega) (by clear * - hne_val; omega)
          (fun h => hvuc (Fin.ext (by clear * - h; omega)))).1
    have hB3 : (bf[0]'(s5_lt0_len hbfl hM3)).dF + (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF +
        (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF ≤ s5ItemsDF bf :=
      hsum_dF3 bf hbfl ⟨0, by clear * - hM3; omega⟩ ⟨ub.val + 1, by clear * - ub; omega⟩ ⟨v.val + 1, by clear * - v; omega⟩
        (by intro h; simp at h) (by intro h; simp at h)
        (fun h => hne_val (show v.val = ub.val by have hv : ub.val + 1 = v.val + 1 := congrArg Fin.val h; clear * - hv; omega))
    have hBv_c : 2 * (b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF ≤ s5ItemsDF bf ∨
        (ebi'[v.val]'(hebl'.symm ▸ v.isLt) = 0 ∧ xb = 2 ∧
          2 * (b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF ≤ s5ItemsDF bf + 1) := by
      rw [hbv_eq]; by_cases hbv2 : (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).deg = 2
      · right; refine ⟨by rw [hbv_eq] at hptv; clear * - hptv hbv2; omega,
          by have := hb_lb _ (List.getElem_mem (n := v.val + 1) (by clear * - v hbfl; omega)); clear * - this hbv2 hxb2; omega,
          h2D_b2 (v.val + 1) (by clear * - v; omega) hbv2⟩
      · left; have hbv3 : 3 ≤ (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).deg := by
          have := hb2 _ (List.getElem_mem (l := bf) (n := v.val + 1) (by clear * - v hbfl; omega)); clear * - this hbv2; omega
        have hle := hub_max' v hbv3; clear * - hle hB3; omega
    have hCv_c : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF ∨
        (eci'[v.val]'(hecl'.symm ▸ v.isLt) = 0 ∧ yc = 2 ∧
          ((c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF + Dm ∨
            2 * (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF + Dm ≤ s5ItemsDF cf + 1)) := by
      by_cases hcv2 : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg = 2
      · right; refine ⟨by clear * - hptv hcv2; omega,
          by have := hc_lb _ (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega))); clear * - this hcv2 hyc2; omega,
          by rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨k, hk, hk_eq⟩
             rw [← hk_eq]; exact (hic_dom_all ⟨k, by clear * - hk hcfl; omega⟩).imp id (fun h => h.2.2)⟩
      · left; have hcv3 : 3 ≤ (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg := by
          have := hc2 _ (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega))); clear * - this hcv2; omega
        rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨k, hk, hk_eq⟩
        rw [← hk_eq] at hcv3 ⊢; exact hic_max' ⟨k, by clear * - hk hcfl; omega⟩ hcv3
    have hpair_eb : ebi'[v.val]'(hebl'.symm ▸ v.isLt) + ebi'[ub.val]'(hebl'.symm ▸ ub.isLt) ≤ ebi'.sum := by
      have hof : ebi' = List.ofFn (fun w : Fin (M - 1) => ebi'[w.val]'(hebl'.symm ▸ w.isLt)) := by
        apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
      rw [congrArg List.sum hof, List.sum_ofFn]
      have hle := Finset.sum_le_sum_of_subset (f := fun w : Fin (M - 1) => ebi'[w.val]'(hebl'.symm ▸ w.isLt))
        (Finset.subset_univ ({v, ub} : Finset (Fin (M - 1))))
      rw [Finset.sum_pair hvub] at hle; exact hle
    have hpair_ec : eci'[v.val]'(hecl'.symm ▸ v.isLt) + eci'[ub.val]'(hecl'.symm ▸ ub.isLt) ≤ eci'.sum := by
      have hof : eci' = List.ofFn (fun w : Fin (M - 1) => eci'[w.val]'(hecl'.symm ▸ w.isLt)) := by
        apply List.ext_getElem (by simp [hecl']); intro i hi _; simp
      rw [congrArg List.sum hof, List.sum_ofFn]
      have hle := Finset.sum_le_sum_of_subset (f := fun w : Fin (M - 1) => eci'[w.val]'(hecl'.symm ▸ w.isLt))
        (Finset.subset_univ ({v, ub} : Finset (Fin (M - 1))))
      rw [Finset.sum_pair hvub] at hle; exact hle
    have hpt_ub := hpt' ub.val ub.isLt
    have hdi_ub : di'[ub.val]'(hdil'.symm ▸ ub.isLt) + (if ub.val = je'.val then de' else 0) ≤ sr := by
      have := List.le_sum_of_mem (List.getElem_mem (l := di') (n := ub.val) (by clear * - ub hdil'; omega))
      split_ifs <;> (clear * - this hdt'; omega)
    have h2eb_sr : 2 * ebi'[v.val]'(hebl'.symm ▸ v.isLt) ≤ c₁ + sr := by
      rw [hbsw_ub] at hpt_ub; clear * - hptv hpt_ub hbv_deg_le hpair_eb hebt' hdi_ub; omega
    refine s5_dmge3_bc_both_cost_le hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f hCap_df hsrc hsrb hxb2 hyc2
      hxb_sum hyc_sum hub_b (Or.inl hCic_lb) hcv_sum (Or.inr ⟨⟨by rw [hbv_eq]; clear * - hB3 hub_gt; omega, hBv_c⟩, hCv_c, ?_⟩)
    by_cases hdp : 0 < d00' + ds' + de'
    · rcases hxor' hdp v.val v.isLt with hz | hz
      · left; rw [hcsw0_eq] at hc0e'
        exact ⟨hz, by clear * - hecv_le hect'; omega, by clear * - hptv hcv_deg_le hic_gap hc0e' hdt' hecv_le hect'; omega⟩
      · right; left; exact ⟨hz, by clear * - hebv_le hebt'; omega, h2eb_sr⟩
    · rcases hbal' hdp v with hz | hz | h2both | ⟨hdi_eq, hdi_oth0⟩
      · left; rw [hcsw0_eq] at hc0e'
        exact ⟨hz, by clear * - hecv_le hect'; omega, by clear * - hptv hcv_deg_le hic_gap hc0e' hdt' hecv_le hect'; omega⟩
      · right; left; exact ⟨hz, by clear * - hebv_le hebt'; omega, h2eb_sr⟩
      · right; right; left; exact h2both
      · right; right; right
        have hds0' : ds' = 0 := by clear * - hdp; omega
        have hde0' : de' = 0 := by clear * - hdp; omega
        simp only [hds0', hde0', ite_self, add_zero] at hptv hpt_ub
        have hdi_ub0 := hdi_oth0 ub (Ne.symm hvub)
        rw [hbsw_ub, hcsw_ub] at hpt_ub
        exact ⟨by clear * - hdp hdi_eq hdi_ub0 hptv hpt_ub hbv_deg_le hpair_eb hebt'; omega,
          by clear * - hdp hdi_eq hdi_ub0 hptv hpt_ub hcv_deg_le hpair_ec hect'; omega⟩


private lemma s5_F3A_dmge3_bswap_cost {M p q t sr b₁ c₁ Dm xb yc d00' ds' de' eb0' ec0' : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hb2 : ∀ it ∈ bf, 2 ≤ it.deg) (hc2 : ∀ it ∈ cf, 2 ≤ it.deg)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (hb_lb : ∀ it ∈ bf, xb ≤ it.deg) (hc_lb : ∀ it ∈ cf, yc ≤ it.deg)
    (hxb2 : 2 ≤ xb) (hyc2 : 2 ≤ yc)
    (hxb_sum : M * (xb - 2) ≤ 1 + sr + c₁) (hyc_sum : M * (yc - 2) ≤ 1 + sr + b₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁) (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (h2D_b2 : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 2 →
      2 * (bf[i]'(by clear * - hi hbfl; omega)).dF ≤ s5ItemsDF bf + 1)
    (ic0 : Fin M)
    (hic_max' : ∀ j : Fin M, 3 ≤ (cf[j.val]'(by clear * - j hcfl; omega)).deg →
      (cf[j.val]'(by clear * - j hcfl; omega)).dF ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF)
    (ub : Fin (M - 1))
    (hCic_or_B : Dm + 1 ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF ∨
      Dm - 2 ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF)
    (hic_dom_all : ∀ j : Fin M, (cf[j.val]'(by clear * - j hcfl; omega)).dF ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF + Dm ∨
      ((cf[j.val]'(by clear * - j hcfl; omega)).deg = 2 ∧ s5ItemO (cf[j.val]'(by clear * - j hcfl; omega)) = 0 ∧
        2 * (cf[j.val]'(by clear * - j hcfl; omega)).dF + Dm ≤ s5ItemsDF cf + 1))
    (hic_gap : (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).deg + xb)
    (hub_gt : (bf[0]'(s5_lt0_len hbfl hM3)).dF < (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF)
    (hub_max' : ∀ w : Fin (M - 1), 3 ≤ (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).deg →
      (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).dF ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF)
    (hub_gap : (bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).deg + yc)
    (b_sw c_sw : List S5Item) (hbswl : b_sw.length = M) (hcswl : c_sw.length = M)
    (hbsw_sub : ∀ it ∈ b_sw, it ∈ bf) (hcsw_sub : ∀ it ∈ c_sw, it ∈ cf)
    (hms_df_c : s5ItemsDF c_sw = s5ItemsDF cf)
    (hbsw0 : b_sw[0]'(s5_lt0_len hbswl hM3) = bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt))
    (hcsw0_eq : c_sw[0]'(s5_lt0_len hcswl hM3) = cf[ic0.val]'(by clear * - ic0 hcfl; omega))
    (hbsw_ub : b_sw[ub.val + 1]'(s5_lt_succ_len hbswl ub.isLt) = bf[0]'(s5_lt0_len hbfl hM3))
    (hbsw_ne : ∀ v : Fin (M - 1), v ≠ ub → b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt) = bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt))
    (hic_c0_or_ub : (c_sw[0]'(s5_lt0_len hcswl hM3) = cf[0]'(s5_lt0_len hcfl hM3)) ∨
      (c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt) = cf[0]'(s5_lt0_len hcfl hM3) ∧
        (cf[0]'(s5_lt0_len hcfl hM3)).dF < (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF))
    (hc_ub_ok : (c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).dF ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF ∨
      ((c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).deg = 2 ∧
        (2 * (c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).dF ≤ s5ItemsDF cf ∨ 3 ≤ xb)))
    (js' je' : Fin (M - 1)) (di' ebi' eci' : List ℕ)
    (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1)
    (hdt' : d00' + ds' + de' + di'.sum = sr)
    (hb0e' : 3 + d00' + ds' + eb0' = (b_sw[0]'(s5_lt0_len hbswl hM3)).deg)
    (hc0e' : 3 + d00' + de' + ec0' = (c_sw[0]'(s5_lt0_len hcswl hM3)).deg)
    (hpt' : ∀ i (hi : i < M - 1),
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je'.val then de' else 0) + ebi'[i]'(hebl'.symm ▸ hi) =
        (b_sw[i + 1]'(s5_succ_lt hbswl hi)).deg ∧
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js'.val then ds' else 0) + eci'[i]'(hecl'.symm ▸ hi) =
        (c_sw[i + 1]'(s5_succ_lt hcswl hi)).deg)
    (hebt' : eb0' + ebi'.sum = c₁) (hect' : ec0' + eci'.sum = b₁)
    (hxor' : 0 < d00' + ds' + de' → ∀ i (hi : i < M - 1),
      ebi'[i]'(hebl'.symm ▸ hi) = 0 ∨ eci'[i]'(hecl'.symm ▸ hi) = 0)
    (hbal' : ¬ (0 < d00' + ds' + de') → ∀ v : Fin (M - 1),
      ebi'[v.val]'(hebl'.symm ▸ v.isLt) = 0 ∨ eci'[v.val]'(hecl'.symm ▸ v.isLt) = 0 ∨
      (0 < ebi'[v.val]'(hebl'.symm ▸ v.isLt) ∧ 0 < eci'[v.val]'(hecl'.symm ▸ v.isLt) ∧
        2 * (ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt)) ≤ b₁ + c₁ + 2) ∨
      (di'[v.val]'(hdil'.symm ▸ v.isLt) = sr ∧ ∀ w : Fin (M - 1), w ≠ v → di'[w.val]'(hdil'.symm ▸ w.isLt) = 0)) :
    ∀ v : Fin (M - 1),
      1 + ((b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF) +
        (ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt)) ≤ (t - M) + q - 1 := by
  have hsum_dF : ∀ (L : List S5Item) (hL : L.length = M) (i : Fin (M - 1)),
      (L[0]'(s5_lt0_len hL hM3)).dF + (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF ≤ s5ItemsDF L := fun L hL i => by
    cases L with | nil => simp at hL; omega | cons a tl =>
      simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := i.val) (by simp at hL; clear * - hL i; omega))); omega
  have hsum_dF3 : ∀ (L : List S5Item) (hL : L.length = M) (i j k : Fin M), i ≠ j → i ≠ k → j ≠ k →
      (L[i.val]'(by clear * - i hL; omega)).dF + (L[j.val]'(by clear * - j hL; omega)).dF +
        (L[k.val]'(by clear * - k hL; omega)).dF ≤ s5ItemsDF L := fun L hL i j k hij hik hjk => by
    have h1 : (L.map S5Item.dF).sum = ∑ m : Fin M, (L[m.val]'(by clear * - m hL; omega)).dF := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro m hm _; simp
    dsimp only [s5ItemsDF]; rw [h1]
    have hle := Finset.sum_le_sum_of_subset (f := fun m : Fin M => (L[m.val]'(by clear * - m hL; omega)).dF)
      (Finset.subset_univ ({i, j, k} : Finset (Fin M)))
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at hle; clear * - hle; omega
  intro v
  have hptv := hpt' v.val v.isLt
  have hebv_le := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := v.val) (by clear * - v hebl'; omega))
  have hecv_le := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := v.val) (by clear * - v hecl'; omega))
  have hbv_deg_le := hb_dom _ (hbsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hbswl; omega)))
  have hcv_deg_le := hc_dom _ (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega)))
  have hcv_sum : (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ s5ItemsDF cf := by
    rw [← hms_df_c, ← hcsw0_eq]; exact hsum_dF c_sw hcswl v
  have hxb_b0 : xb ≤ (b_sw[0]'(s5_lt0_len hbswl hM3)).deg := hb_lb _ (hbsw_sub _ (List.getElem_mem _))
  have hyc_c0 : yc ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).deg := hc_lb _ (hcsw_sub _ (List.getElem_mem _))
  by_cases hvub : v = ub
  · subst v
    have hB_ub := hsum_dF bf hbfl ub
    have hxb3_eb : 3 ≤ xb → ebi'[ub.val]'(hebl'.symm ▸ ub.isLt) + (M - 2) ≤ c₁ + sr := fun hxb3 => by
      have hof_e : ebi'.sum = ebi'[ub.val]'(hebl'.symm ▸ ub.isLt) +
          ∑ w ∈ Finset.univ.erase ub, ebi'[w.val]'(hebl'.symm ▸ w.isLt) := by
        have hof : ebi' = List.ofFn (fun w : Fin (M - 1) => ebi'[w.val]'(hebl'.symm ▸ w.isLt)) := by
          apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
        rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ ub)]
      have hof_d : ∑ w ∈ Finset.univ.erase ub, di'[w.val]'(hdil'.symm ▸ w.isLt) ≤ di'.sum := by
        have hof : di' = List.ofFn (fun w : Fin (M - 1) => di'[w.val]'(hdil'.symm ▸ w.isLt)) := by
          apply List.ext_getElem (by simp [hdil']); intro i hi _; simp
        rw [congrArg List.sum hof, List.sum_ofFn]; exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
      have hof_de : ∑ w ∈ Finset.univ.erase ub, (if w.val = je'.val then de' else 0) ≤ de' := by
        calc _ ≤ ∑ w : Fin (M - 1), (if w.val = je'.val then de' else 0) :=
              Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
          _ = de' := by
              rw [Finset.sum_eq_single je' (fun w _ hne => if_neg (fun h => hne (Fin.ext h))) (by simp)]; simp
      have hlb : M - 2 ≤ ∑ w ∈ Finset.univ.erase ub,
          (di'[w.val]'(hdil'.symm ▸ w.isLt) + (if w.val = je'.val then de' else 0) + ebi'[w.val]'(hebl'.symm ▸ w.isLt)) := by
        calc M - 2 = ∑ _ ∈ Finset.univ.erase ub, (1 : ℕ) := by
              clear * - hM3; simp [Finset.card_erase_of_mem (Finset.mem_univ ub)]; omega
          _ ≤ _ := Finset.sum_le_sum (fun w _ => by
              have hw := (hpt' w.val w.isLt).1
              have hlbw := hb_lb _ (hbsw_sub _ (List.getElem_mem (n := w.val + 1) (by clear * - w hbswl; omega)))
              clear * - hw hlbw hxb3; omega)
      simp only [Finset.sum_add_distrib] at hlb
      clear * - hlb hof_e hof_d hof_de hebt' hdt'; omega
    have hCv_ub : (c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).dF ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF ∨
        (eci'[ub.val]'(hecl'.symm ▸ ub.isLt) = 0 ∧ yc = 2 ∧
          ((c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).dF ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF + Dm ∨
            2 * (c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).dF + Dm ≤ s5ItemsDF cf + 1) ∧
          (2 * (c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).dF ≤ s5ItemsDF cf ∨
            ebi'[ub.val]'(hebl'.symm ▸ ub.isLt) + (M - 2) ≤ c₁ + sr)) := by
      rcases hc_ub_ok with hle | ⟨hd2, h2c_or_xb⟩
      · exact Or.inl hle
      · right; refine ⟨by clear * - hptv hd2; omega,
          by have := hc_lb _ (hcsw_sub _ (List.getElem_mem (n := ub.val + 1) (by clear * - ub hcswl; omega))); clear * - this hd2 hyc2; omega,
          by rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (n := ub.val + 1) (by clear * - ub hcswl; omega))) with ⟨k, hk, hk_eq⟩
             rw [← hk_eq]; exact (hic_dom_all ⟨k, by clear * - hk hcfl; omega⟩).imp id (fun h => h.2.2),
          h2c_or_xb.imp id hxb3_eb⟩
    have hec_ub_ok : 2 * eci'[ub.val]'(hecl'.symm ▸ ub.isLt) ≤ 1 + sr + b₁ ∨
        (2 * eci'[ub.val]'(hecl'.symm ▸ ub.isLt) ≤ 1 + sr + b₁ + xb ∧
          (Dm + 1 ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF ∨
            (c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).dF + 1 ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF)) := by
      rcases hic_c0_or_ub with hc0_eq | ⟨hcub_eq, hc0_lt⟩
      · left; rw [hc0_eq] at hc0e'; clear * - hptv hcv_deg_le hc0e' hdt' hecv_le hect'; omega
      · right; rw [hcsw0_eq] at hc0e'
        exact ⟨by clear * - hptv hcv_deg_le hic_gap hc0e' hdt' hecv_le hect'; omega,
          Or.inr (by rw [hcub_eq]; clear * - hc0_lt; omega)⟩
    refine s5_dmge3_bc_both_cost_le hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f hCap_df hsrc hsrb hxb2 hyc2
      hxb_sum hyc_sum hub_b (hCic_or_B.elim Or.inl (fun h => Or.inr ⟨hDm_ex, by rw [hbsw_ub]; clear * - hB_ub h; omega⟩)) hcv_sum
      (Or.inl ⟨by rw [hbsw_ub]; clear * - hub_gt hB_ub; omega, hCv_ub, ?_⟩)
    by_cases hdp : 0 < d00' + ds' + de'
    · rcases hxor' hdp ub.val ub.isLt with hz | hz
      · left; exact ⟨hz, by clear * - hecv_le hect'; omega, hec_ub_ok⟩
      · right; left; rw [hbsw0] at hb0e'
        exact ⟨hz, by clear * - hebv_le hebt'; omega, by clear * - hptv hbv_deg_le hub_gap hb0e' hdt' hebv_le hebt'; omega⟩
    · rcases hbal' hdp ub with hz | hz | h2both | ⟨hdi_eq, hdi_oth0⟩
      · left; exact ⟨hz, by clear * - hecv_le hect'; omega, hec_ub_ok⟩
      · right; left; rw [hbsw0] at hb0e'
        exact ⟨hz, by clear * - hebv_le hebt'; omega, by clear * - hptv hbv_deg_le hub_gap hb0e' hdt' hebv_le hebt'; omega⟩
      · right; right; left; exact h2both.2.2
      · right; right; right
        have hsub_b : ebi'[ub.val]'(hebl'.symm ▸ ub.isLt) + (xb - 3) + (M - 2) * (xb - 2) ≤ c₁ := by
          have hof_e : ebi'.sum = ebi'[ub.val]'(hebl'.symm ▸ ub.isLt) +
              ∑ w ∈ Finset.univ.erase ub, ebi'[w.val]'(hebl'.symm ▸ w.isLt) := by
            have hof : ebi' = List.ofFn (fun w : Fin (M - 1) => ebi'[w.val]'(hebl'.symm ▸ w.isLt)) := by
              apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
            rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ ub)]
          have hlb_sum : (M - 2) * (xb - 2) ≤ ∑ w ∈ Finset.univ.erase ub, ebi'[w.val]'(hebl'.symm ▸ w.isLt) := by
            have hds0' : ds' = 0 := by clear * - hdp; omega
            have hde0' : de' = 0 := by clear * - hdp; omega
            calc (M - 2) * (xb - 2) = ∑ _ ∈ Finset.univ.erase ub, (xb - 2) := by
                  clear * - hM3; simp [Finset.card_erase_of_mem (Finset.mem_univ ub)]; omega
              _ ≤ _ := Finset.sum_le_sum (fun w hw => by
                  have hw' := hpt' w.val w.isLt
                  simp only [hds0', hde0', ite_self, add_zero] at hw'
                  have hdw0 := hdi_oth0 w (Finset.ne_of_mem_erase hw)
                  have hlb := hb_lb _ (hbsw_sub _ (List.getElem_mem (n := w.val + 1) (by clear * - w hbswl; omega)))
                  clear * - hw' hdw0 hlb; omega)
          clear * - hdp hof_e hlb_sum hebt' hb0e' hxb_b0; omega
        have hsub_c : eci'[ub.val]'(hecl'.symm ▸ ub.isLt) + (yc - 3) + (M - 2) * (yc - 2) ≤ b₁ := by
          have hof_e : eci'.sum = eci'[ub.val]'(hecl'.symm ▸ ub.isLt) +
              ∑ w ∈ Finset.univ.erase ub, eci'[w.val]'(hecl'.symm ▸ w.isLt) := by
            have hof : eci' = List.ofFn (fun w : Fin (M - 1) => eci'[w.val]'(hecl'.symm ▸ w.isLt)) := by
              apply List.ext_getElem (by simp [hecl']); intro i hi _; simp
            rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ ub)]
          have hlb_sum : (M - 2) * (yc - 2) ≤ ∑ w ∈ Finset.univ.erase ub, eci'[w.val]'(hecl'.symm ▸ w.isLt) := by
            have hds0' : ds' = 0 := by clear * - hdp; omega
            have hde0' : de' = 0 := by clear * - hdp; omega
            calc (M - 2) * (yc - 2) = ∑ _ ∈ Finset.univ.erase ub, (yc - 2) := by
                  clear * - hM3; simp [Finset.card_erase_of_mem (Finset.mem_univ ub)]; omega
              _ ≤ _ := Finset.sum_le_sum (fun w hw => by
                  have hw' := hpt' w.val w.isLt
                  simp only [hds0', hde0', ite_self, add_zero] at hw'
                  have hdw0 := hdi_oth0 w (Finset.ne_of_mem_erase hw)
                  have hlb := hc_lb _ (hcsw_sub _ (List.getElem_mem (n := w.val + 1) (by clear * - w hcswl; omega)))
                  clear * - hw' hdw0 hlb; omega)
          clear * - hdp hof_e hlb_sum hect' hc0e' hyc_c0; omega
        have hds0' : ds' = 0 := by clear * - hdp; omega
        have hde0' : de' = 0 := by clear * - hdp; omega
        simp only [hds0', hde0', ite_self, add_zero] at hptv
        rw [hbsw0] at hb0e'
        refine ⟨hsub_b, by clear * - hdp hdi_eq hptv hbv_deg_le hub_gap hb0e' hebv_le hebt'; omega, hsub_c, ?_⟩
        rcases hic_c0_or_ub with hc0_eq | ⟨hcub_eq, hc0_lt⟩
        · left; rw [hc0_eq] at hc0e'; clear * - hdp hdi_eq hptv hcv_deg_le hc0e' hecv_le hect'; omega
        · right; rw [hcsw0_eq] at hc0e'
          exact ⟨by clear * - hdp hdi_eq hptv hcv_deg_le hic_gap hc0e' hecv_le hect'; omega,
            Or.inr (by rw [hcub_eq]; clear * - hc0_lt; omega)⟩
  · have hne_val : v.val ≠ ub.val := fun h => hvub (Fin.ext h)
    have hbv_eq := hbsw_ne v hvub
    have hB3 : (bf[0]'(s5_lt0_len hbfl hM3)).dF + (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF +
        (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF ≤ s5ItemsDF bf :=
      hsum_dF3 bf hbfl ⟨0, by clear * - hM3; omega⟩ ⟨ub.val + 1, by clear * - ub; omega⟩ ⟨v.val + 1, by clear * - v; omega⟩
        (by intro h; simp at h) (by intro h; simp at h)
        (fun h => hne_val (show v.val = ub.val by have hv : ub.val + 1 = v.val + 1 := congrArg Fin.val h; clear * - hv; omega))
    have hBv_c : 2 * (b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF ≤ s5ItemsDF bf ∨
        (ebi'[v.val]'(hebl'.symm ▸ v.isLt) = 0 ∧ xb = 2 ∧
          2 * (b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF ≤ s5ItemsDF bf + 1) := by
      rw [hbv_eq]; by_cases hbv2 : (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).deg = 2
      · right; refine ⟨by rw [hbv_eq] at hptv; clear * - hptv hbv2; omega,
          by have := hb_lb _ (List.getElem_mem (n := v.val + 1) (by clear * - v hbfl; omega)); clear * - this hbv2 hxb2; omega,
          h2D_b2 (v.val + 1) (by clear * - v; omega) hbv2⟩
      · left; have hbv3 : 3 ≤ (bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).deg := by
          have := hb2 _ (List.getElem_mem (l := bf) (n := v.val + 1) (by clear * - v hbfl; omega)); clear * - this hbv2; omega
        have hle := hub_max' v hbv3; clear * - hle hB3; omega
    have hCv_c : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF ∨
        (eci'[v.val]'(hecl'.symm ▸ v.isLt) = 0 ∧ yc = 2 ∧
          ((c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF + Dm ∨
            2 * (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF + Dm ≤ s5ItemsDF cf + 1)) := by
      by_cases hcv2 : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg = 2
      · right; refine ⟨by clear * - hptv hcv2; omega,
          by have := hc_lb _ (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega))); clear * - this hcv2 hyc2; omega,
          by rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨k, hk, hk_eq⟩
             rw [← hk_eq]; exact (hic_dom_all ⟨k, by clear * - hk hcfl; omega⟩).imp id (fun h => h.2.2)⟩
      · left; have hcv3 : 3 ≤ (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg := by
          have := hc2 _ (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega))); clear * - this hcv2; omega
        rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨k, hk, hk_eq⟩
        rw [← hk_eq] at hcv3 ⊢; exact hic_max' ⟨k, by clear * - hk hcfl; omega⟩ hcv3
    have hpair_eb : ebi'[v.val]'(hebl'.symm ▸ v.isLt) + ebi'[ub.val]'(hebl'.symm ▸ ub.isLt) ≤ ebi'.sum := by
      have hof : ebi' = List.ofFn (fun w : Fin (M - 1) => ebi'[w.val]'(hebl'.symm ▸ w.isLt)) := by
        apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
      rw [congrArg List.sum hof, List.sum_ofFn]
      have hle := Finset.sum_le_sum_of_subset (f := fun w : Fin (M - 1) => ebi'[w.val]'(hebl'.symm ▸ w.isLt))
        (Finset.subset_univ ({v, ub} : Finset (Fin (M - 1))))
      rw [Finset.sum_pair hvub] at hle; exact hle
    have hpair_ec : eci'[v.val]'(hecl'.symm ▸ v.isLt) + eci'[ub.val]'(hecl'.symm ▸ ub.isLt) ≤ eci'.sum := by
      have hof : eci' = List.ofFn (fun w : Fin (M - 1) => eci'[w.val]'(hecl'.symm ▸ w.isLt)) := by
        apply List.ext_getElem (by simp [hecl']); intro i hi _; simp
      rw [congrArg List.sum hof, List.sum_ofFn]
      have hle := Finset.sum_le_sum_of_subset (f := fun w : Fin (M - 1) => eci'[w.val]'(hecl'.symm ▸ w.isLt))
        (Finset.subset_univ ({v, ub} : Finset (Fin (M - 1))))
      rw [Finset.sum_pair hvub] at hle; exact hle
    have hpt_ub := hpt' ub.val ub.isLt
    have hdi_ub : di'[ub.val]'(hdil'.symm ▸ ub.isLt) + (if ub.val = je'.val then de' else 0) ≤ sr := by
      have := List.le_sum_of_mem (List.getElem_mem (l := di') (n := ub.val) (by clear * - ub hdil'; omega))
      split_ifs <;> (clear * - this hdt'; omega)
    have h2eb_sr : 2 * ebi'[v.val]'(hebl'.symm ▸ v.isLt) ≤ c₁ + sr := by
      rw [hbsw_ub] at hpt_ub; clear * - hptv hpt_ub hbv_deg_le hpair_eb hebt' hdi_ub; omega
    refine s5_dmge3_bc_both_cost_le hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f hCap_df hsrc hsrb hxb2 hyc2
      hxb_sum hyc_sum hub_b (hCic_or_B.elim Or.inl (fun h => Or.inr ⟨hDm_ex, by rw [hbv_eq]; clear * - hB3 h; omega⟩)) hcv_sum
      (Or.inr ⟨⟨by rw [hbv_eq]; clear * - hB3 hub_gt; omega, hBv_c⟩, hCv_c, ?_⟩)
    by_cases hdp : 0 < d00' + ds' + de'
    · rcases hxor' hdp v.val v.isLt with hz | hz
      · left; rw [hcsw0_eq] at hc0e'
        exact ⟨hz, by clear * - hecv_le hect'; omega, by clear * - hptv hcv_deg_le hic_gap hc0e' hdt' hecv_le hect'; omega⟩
      · right; left; exact ⟨hz, by clear * - hebv_le hebt'; omega, h2eb_sr⟩
    · rcases hbal' hdp v with hz | hz | h2both | ⟨hdi_eq, hdi_oth0⟩
      · left; rw [hcsw0_eq] at hc0e'
        exact ⟨hz, by clear * - hecv_le hect'; omega, by clear * - hptv hcv_deg_le hic_gap hc0e' hdt' hecv_le hect'; omega⟩
      · right; left; exact ⟨hz, by clear * - hebv_le hebt'; omega, h2eb_sr⟩
      · right; right; left; exact h2both
      · right; right; right
        have hds0' : ds' = 0 := by clear * - hdp; omega
        have hde0' : de' = 0 := by clear * - hdp; omega
        simp only [hds0', hde0', ite_self, add_zero] at hptv hpt_ub
        have hdi_ub0 := hdi_oth0 ub (Ne.symm hvub)
        rw [hbsw_ub] at hpt_ub
        refine ⟨by clear * - hdp hdi_eq hdi_ub0 hptv hpt_ub hbv_deg_le hpair_eb hebt'; omega, ?_⟩
        rcases hic_c0_or_ub with hc0_eq | ⟨hcub_eq, _⟩
        · rw [hc0_eq] at hc0e'; clear * - hdp hdi_eq hptv hcv_deg_le hc0e' hecv_le hect'; omega
        · rw [hcub_eq] at hpt_ub; clear * - hdp hdi_eq hdi_ub0 hptv hpt_ub hcv_deg_le hpair_ec hect'; omega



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


private def S5Dmge3Cert (_d p q t sr b₁ c₁ : ℕ) (bm cm : Multiset S5Item) : Prop :=
  ∀ (n : ℕ) (bf cf : List S5Item),
    (hbf : bf.length = n + 3) → (hcf : cf.length = n + 3) →
    (bf : Multiset S5Item) = bm → (cf : Multiset S5Item) = cm →
    (n + 4 ≤ t ∧ n + 3 ≤ p + q - 2) →
    (∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1) →
    ∃ (π σ : Perm (Fin (n + 3))) (d eb ec gb gc : ℕ) (m : Fin 3 → ℕ) (jb jc : Fin (n + 2))
      (r hb hc : Fin (n + 2) → ℕ) (P : Fin (n + 2) → Fin 3) (Q : Fin (n + 3) → Fin 3 → ℕ)
      (T : Fin (n + 3) → Fin 3 → List ℕ),
      let S x := univ.filter (P · = x)
      let K x := (S x).card + (S (x + 2)).card + 1 + (∑ i : Fin (n + 3), (Q i x + (T i x).sum)) + m x
      (∀ i, (∑ x : Fin 3, Q i x) = (bf[(π i).val]'(by omega)).dF ∧
        (T i 0 ++ T i 1 ++ T i 2).Perm ((cf[(σ i).val]'(by omega)).ops.map s5OpDF)) ∧
      (d = 0 ∨ ∃ x, S x = ∅) ∧ (0 < eb → 0 < ec → jb ≠ jc) ∧
      d + eb + ec + ∑ x, r x = sr ∧ gb + ∑ x, hb x = c₁ ∧ gc + ∑ x, hc x = b₁ ∧
      3 + d + eb + gb = (bf[(π 0).val]'(by omega)).deg ∧ 3 + d + ec + gc = (cf[(σ 0).val]'(by omega)).deg ∧
      (∀ x : Fin (n + 2),
        2 + r x + (if x = jc then ec else 0) + hb x = (bf[(π x.succ).val]'(by omega)).deg ∧
        2 + r x + (if x = jb then eb else 0) + hc x = (cf[(σ x.succ).val]'(by omega)).deg ∧
        Q x.succ (P x + 2) = 0 ∧ T x.succ (P x + 2) = []) ∧
      (∑ x, m x) = b₁ + c₁ ∧ K 0 = t ∧ K 1 = p ∧ K 2 = q ∧
      ∀ x, (∑ y ∈ S x, (hb y + hc y)) ≤ m x + m (x + 1)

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
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  intro n bf' _ hbf' _ hbm _ hlow _
  have hM : M = n + 3 := by
    have h1 := congrArg Multiset.card hbm; simp only [Multiset.coe_card, hbf', hbfl] at h1; exact h1.symm
  subst hM; exact (hhi hlow).elim

private lemma s5_tagged_fin3_part_props (L : List (S5Op × Fin 3)) :
    let part (k : Fin 3) := (L.filter (fun z => decide (z.2 = k))).map (fun z => s5OpDF z.1)
    (part 0 ++ part 1 ++ part 2).Perm ((L.map Prod.fst).map s5OpDF) ∧
    (∀ k : Fin 3, (part k).sum = (L.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum) ∧
    (∀ k : Fin 3, (∀ z ∈ L, z.2 ≠ k) → part k = []) := by
  induction L with
  | nil => exact ⟨List.Perm.refl _, fun _ => rfl, fun _ _ => rfl⟩
  | cons a tl ih =>
    rcases ih with ⟨hp, hsum, hnil⟩
    refine ⟨?_, fun k => ?_, fun k hne => ?_⟩
    · simp only [List.filter_cons, List.map_cons]
      generalize ha : a.2 = k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_cons]
      · exact hp.cons (s5OpDF a.1)
      · exact (List.perm_middle.append_right _).trans (hp.cons (s5OpDF a.1))
      · exact List.perm_middle.trans (hp.cons (s5OpDF a.1))
    · simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hk : a.2 = k
      · simp only [hk, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, hsum k]
      · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceIte, zero_add, hsum k]
    · simp only [List.filter_cons]
      have hne0 : a.2 ≠ k := hne a (by simp)
      simp only [hne0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hnil k (fun z hz => hne z (by simp [hz]))

private lemma s5_tagged_ones_countP_props (L : List (S5Op × Fin 3)) (h1 : ∀ z ∈ L, s5OpDF z.1 = 1) :
    let q (k : Fin 3) := L.countP (fun z => decide (z.2 = k))
    (∑ k : Fin 3, q k) = s5OpsDF (L.map Prod.fst) ∧
    (∀ k : Fin 3, q k = (L.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum) ∧
    (∀ k : Fin 3, (∀ z ∈ L, z.2 ≠ k) → q k = 0) := by
  induction L with
  | nil => simp [s5OpsDF]
  | cons a tl ih =>
    rcases ih (fun z hz => h1 z (by simp [hz])) with ⟨hs, hf, hz⟩
    have ha1 : s5OpDF a.1 = 1 := h1 a (by simp)
    refine ⟨?_, fun k => ?_, fun k hne => ?_⟩
    · simp only [Fin.sum_univ_three, List.countP_cons, List.map_cons, s5OpsDF, ha1] at hs ⊢
      generalize ha : a.2 = k
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega
    · simp only [List.countP_cons, List.map_cons, List.sum_cons, ha1, hf k]
      by_cases hk : a.2 = k <;> simp [hk, Nat.add_comm]
    · rw [List.countP_eq_zero]; intro z hz; simp [hne z hz]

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
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  intro n bf cf hbf hcf hbm hcm _ hbf_op1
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
  let π : Perm (Fin (n + 3)) := eb.trans (σb.trans (finCongr hblen))
  let σ : Perm (Fin (n + 3)) := ec.trans (σc.trans (finCongr hclen))
  have hπb : ∀ i : Fin (n + 3), bf[(π i).val]'(by omega) = b_cur[i.val]'(by omega) := fun i => by
    have h := hσb (eb i); simpa [π, eb] using h.symm
  have hσc' : ∀ i : Fin (n + 3), cf[(σ i).val]'(by omega) = c_in[i.val]'(by omega) := fun i => by
    have h := hσc (ec i); simpa [σ, ec] using h.symm
  have hbcur_op1 : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit =>
    hbf_op1 it (hpb.mem_iff.mp hit)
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
  let r : Fin (n + 2) → ℕ := fun u => d_int[u.val]'(by clear * - hdil u; omega)
  let hb : Fin (n + 2) → ℕ := fun u => eb_int[u.val]'(by clear * - hebl u; omega)
  let hc : Fin (n + 2) → ℕ := fun u => ec_int[u.val]'(by clear * - hecl u; omega)
  let wL : Fin (n + 3) → List (S5Op × Fin 3) := Fin.cases wOps0 wOpsI
  let cL : Fin (n + 3) → List (S5Op × Fin 3) := Fin.cases cOps0 cOpsI
  let Q (i : Fin (n + 3)) (k : Fin 3) : ℕ := (wL i).countP (fun z => decide (z.2 = k))
  let T (i : Fin (n + 3)) (k : Fin 3) : List ℕ := ((cL i).filter (fun z => decide (z.2 = k))).map (fun z => s5OpDF z.1)
  have hwL_map : ∀ i : Fin (n + 3), (wL i).map Prod.fst = (b_cur[i.val]'(by omega)).ops := fun i =>
    Fin.cases hw0_map hwI_map i
  have hcL_map : ∀ i : Fin (n + 3), (cL i).map Prod.fst = (c_in[i.val]'(by omega)).ops := fun i =>
    Fin.cases hc0_map hcI_map i
  have hwL_op1 : ∀ i : Fin (n + 3), ∀ z ∈ wL i, s5OpDF z.1 = 1 := fun i z hz =>
    hbcur_op1 _ (List.getElem_mem _) z.1 (by rw [← hwL_map i]; exact List.mem_map_of_mem hz)
  have hsum_d : (∑ x : Fin (n + 2), r x) = d_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hdil]); intro i hi _; simp only [List.getElem_ofFn, r]
  have hsum_eb : (∑ x : Fin (n + 2), hb x) = eb_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hebl]); intro i hi _; simp only [List.getElem_ofFn, hb]
  have hsum_ec : (∑ x : Fin (n + 2), hc x) = ec_int.sum := by
    rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hecl]); intro i hi _; simp only [List.getElem_ofFn, hc]
  have hsum_face : ∀ k : Fin 3,
      (∑ i : Fin (n + 3), (Q i k + (T i k).sum)) =
      (wOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum +
      (cOps0.map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum +
      (∑ u : Fin (n + 2), ((wOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum) +
      (∑ u : Fin (n + 2), ((cOpsI u).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum) := fun k => by
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ (n := n + 2), Fin.sum_univ_succ (n := n + 2)]
    have hQ : ∀ i, Q i k = ((wL i).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum :=
      fun i => (s5_tagged_ones_countP_props (wL i) (hwL_op1 i)).2.1 k
    have hT : ∀ i, (T i k).sum = ((cL i).map (fun z : S5Op × Fin 3 => if z.2 = k then s5OpDF z.1 else 0)).sum :=
      fun i => (s5_tagged_fin3_part_props (cL i)).2.1 k
    simp_rw [hQ, hT]
    simp only [wL, cL, Fin.cases_zero, Fin.cases_succ]; omega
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
  refine ⟨π, σ, d_00, d_start, d_end, eb0, ec0, m, js, je, r, hb, hc, P, Q, T,
    ?_, ?_, hjs_ne, by rw [hsum_d]; exact hd_tot, by rw [hsum_eb]; exact heb_tot, by rw [hsum_ec]; exact hec_tot,
    by rw [hπb 0]; exact hb0_eq, by rw [hσc' 0]; exact hc0_eq, ?_, by simp [Fin.sum_univ_three, m, hE_eq],
    ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_⟩
    · rw [hπb i, S5Item.dF, ← hwL_map i]; exact (s5_tagged_ones_countP_props (wL i) (hwL_op1 i)).1
    · rw [hσc' i, ← hcL_map i]; exact (s5_tagged_fin3_part_props (cL i)).1
  · rcases hd00_ok with h1 | h2 | h3 | h4
    · exact Or.inr ⟨0, Finset.card_eq_zero.mp (by rw [← hU0c, hP1l]; omega)⟩
    · exact Or.inr ⟨1, Finset.card_eq_zero.mp (by rw [← hU1c, hP2l]; omega)⟩
    · exact Or.inr ⟨2, Finset.card_eq_zero.mp (by rw [← hU2c, hP3l]; omega)⟩
    · exact Or.inl h4
  · intro x
    have hpx := hpt x.val x.isLt
    have hforb_w : ∀ z ∈ wOpsI x, z.2 ≠ P x + 2 := fun z hz heq => by
      rcases hcov x with h1 | h2 | h3
      · rw [(hP0 x).mpr h1] at heq; have := (hP1_t x h1).1 z hz; rw [heq] at this; simp at this
      · rw [(hP1 x).mpr h2] at heq; have := (hP2_t x h2).1 z hz; rw [heq] at this; simp at this
      · rw [(hP2 x).mpr h3] at heq; have := (hP3_t x h3).1 z hz; rw [heq] at this; simp at this
    have hforb_c : ∀ z ∈ cOpsI x, z.2 ≠ P x + 2 := fun z hz heq => by
      rcases hcov x with h1 | h2 | h3
      · rw [(hP0 x).mpr h1] at heq; have := (hP1_t x h1).2 z hz; rw [heq] at this; simp at this
      · rw [(hP1 x).mpr h2] at heq; have := (hP2_t x h2).2 z hz; rw [heq] at this; simp at this
      · rw [(hP2 x).mpr h3] at heq; have := (hP3_t x h3).2 z hz; rw [heq] at this; simp at this
    exact ⟨by simpa [r, hb, hπb x.succ, Fin.ext_iff] using hpx.1,
      by simpa [r, hc, hσc' x.succ, Fin.ext_iff] using hpx.2,
      (s5_tagged_ones_countP_props (wL x.succ) (hwL_op1 x.succ)).2.2 (P x + 2) (by simpa [wL] using hforb_w),
      (s5_tagged_fin3_part_props (cL x.succ)).2.2 (P x + 2) (by simpa [cL] using hforb_c)⟩
  · dsimp only; simp only [zero_add]; rw [← hU0c, ← hU2c, hP1l, hP3l, hsum_face 0]; dsimp only [m]; clear * - hl1 hl3 hF0'; omega
  · dsimp only; simp only [Fin.reduceAdd]; rw [← hU1c, ← hU0c, hP2l, hP1l, hsum_face 1]; dsimp only [m]; clear * - hl1 hl2 hF1'; omega
  · dsimp only; simp only [Fin.reduceAdd]; rw [← hU2c, ← hU1c, hP3l, hP2l, hsum_face 2]; dsimp only [m]; clear * - hl2 hl3 hF2'; omega
  · intro k; fin_cases k
    · simpa [hb, hc, m] using hU0s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW1
    · simpa [hb, hc, m] using hU1s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW2
    · simpa [hb, hc, m] using hU2s (fun u => eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ▸ hW3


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
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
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
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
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
        S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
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
          S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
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
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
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
        S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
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


private lemma s5_F3A_dmge3_close_alloc {d M p q t sr b₁ c₁ Dm d_00 d_start d_end eb0 ec0 : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (b_cur c_in : List S5Item) (hblen : b_cur.length = M) (hclen : c_in.length = M)
    (hb_all : ∀ it ∈ b_cur, it.valid true) (hc_all : ∀ it ∈ c_in, it.valid false)
    (hb_op1 : ∀ it ∈ b_cur, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hc_ops : ∀ it ∈ c_in, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hb_d2 : ∀ z ∈ b_cur, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ b_cur.erase z, z.dF ≤ w.dF + 1)
    (hCap0 : Dm + max (Dm - 2) ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1) ≤
      b₁ + c₁ + s5ItemsDF b_cur + s5ItemsU1 c_in)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF b_cur + s5ItemsDF c_in)
    (hDm_ex : Dm ≤ s5ItemsDF c_in)
    (hO_dom : ∀ u : Fin (M - 1),
      ((c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF + Dm ∨
        ((c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg = 2 ∧
          s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) = 0 ∧
          2 * (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF + Dm ≤ s5ItemsDF c_in + 1)) ∧
      (Dm - 2 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
        s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
          s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
          (max (Dm - 2) ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1) - (Dm - 2)) + Dm))
    (hC_tight :
      ((∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
          (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∧
        Dm + 1 ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF ∧
        ((∃ z ∈ b_cur, z.deg = 2) → ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg + 2)) ∨
      (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg) ∨
      ((b_cur[0]'(s5_lt0 hblen hM3)).deg = 3 →
        (c_in[0]'(s5_lt0 hclen hM3)).deg = 3 →
        c₁ = 1 → (t - M) + q - 1 < 3 + (s5ItemsDF b_cur - (b_cur[0]'(s5_lt0 hblen hM3)).dF) + (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
      ((Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
          (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
              ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) ∨
        4 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg ∨
        4 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg ∨
        (((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
          ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
            (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
        (∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (b_cur[u1.val + 1]'(s5_succ_lt hblen u1.isLt)).dF ∧
          1 ≤ (b_cur[u2.val + 1]'(s5_succ_lt hblen u2.isLt)).dF))))
    (hdom_or_strict : (∀ it ∈ b_cur, it.deg ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg) ∨
      ((Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
          (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
              ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) ∨
        4 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).deg ∨
        4 ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg ∨
        (((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
          ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
            (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
        (∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (b_cur[u1.val + 1]'(s5_succ_lt hblen u1.isLt)).dF ∧
          1 ≤ (b_cur[u2.val + 1]'(s5_succ_lt hblen u2.isLt)).dF))))
    (hub_b : 3 + sr + s5ItemsDF b_cur ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ b_cur, it.deg = 3) ∧ (∀ it ∈ c_in, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (js je : Fin (M - 1)) (d_int eb_int ec_int : List ℕ)
    (hdil : d_int.length = M - 1) (hebl : eb_int.length = M - 1) (hecl : ec_int.length = M - 1)
    (hDm_hub : Dm - 2 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∨
      (Dm - 2 ≤ (eb0 + ec0) + (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
        (Dm - 1 ≤ (eb0 + ec0) + (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∨
          ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
            1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
              (b_cur[u1.val + 1]'(s5_succ_lt hblen u1.isLt)).dF + (c_in[u1.val + 1]'(s5_succ_lt hclen u1.isLt)).u1 ∧
            1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
              (b_cur[u2.val + 1]'(s5_succ_lt hblen u2.isLt)).dF + (c_in[u2.val + 1]'(s5_succ_lt hclen u2.isLt)).u1)))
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
    (hxor_all : 0 < d_00 + d_start + d_end → ∀ i (hi : i < M - 1),
      eb_int[i]'(hebl.symm ▸ hi) = 0 ∨ ec_int[i]'(hecl.symm ▸ hi) = 0)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF b_cur + s5ItemsDF c_in + b₁ + c₁)
    (hcost_leB : ∀ u : Fin (M - 1),
      1 + ((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).dF + (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF) +
        (eb_int[u.val]'(hebl.symm ▸ u.isLt) + ec_int[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hd : d = p + q + t + sr + s5ItemsDS b_cur + s5ItemsDS c_in) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
  have hb_u1_eq : ∀ it ∈ b_cur, (it.ops.filter (fun op => decide (s5OpDF op = 1))).length = it.dF :=
    fun it hit => (s5Item_u1_only_O0 it (hb_op1 it hit)).2
  have hb_gt1_0 : ∀ it ∈ b_cur, ((it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum = 0 :=
    fun it hit => (s5Item_u1_only_O0 it (hb_op1 it hit)).1
  have hc_split : ∀ it ∈ c_in,
      ((it.ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum +
        (it.ops.filter (fun op => decide (s5OpDF op = 1))).length = it.dF := fun it hit => by
    have h := s5Item_dF_eq_u1_add_O it (fun op hop => (hc_ops it hit op hop).1)
    dsimp only [S5Item.u1, s5ItemU1, s5ItemO] at h; clear * - h; omega
  have hbd_b : ∀ it ∈ b_cur, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
    have h := hb_op1 it hit op hop; clear * - h hDm3; omega
  have hmap_fr : ∀ {n : ℕ} (f : Fin n → ℕ), ((List.finRange n).map f).sum = ∑ u : Fin n, f u := by
    intro n f; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
  have hcap_sum : ∀ (b' : List S5Item) (hb'l : b'.length = M) (hb'ms : (b' : Multiset S5Item) = (b_cur : Multiset S5Item))
      (ebi' eci' : List ℕ) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      eb0 + ebi'.sum = c₁ → ec0 + eci'.sum = b₁ →
      (eb0 + ec0) +
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
          (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum =
      b₁ + c₁ + s5ItemsDF b_cur + s5ItemsU1 c_in := by
    intro b' hb'l hb'ms ebi' eci' hebl' hecl' hebt' hect'
    have hb'_sub : ∀ it ∈ b', it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hb'ms ▸ Multiset.mem_coe.mpr hit)
    have hms_df : s5ItemsDF b' = s5ItemsDF b_cur := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hb'ms
    have hLsum : ∀ (L : List ℕ) (hL : L.length = M - 1), L.sum = ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => L[u.val]'(by clear * - u hL; omega))).sum := by
      intro L hL; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro i hi _; simp
    have hsp_b : ((b'[0]'(by clear * - hM3 hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum =
        s5ItemsDF b' := by
      rw [hb_u1_eq _ (hb'_sub _ (List.getElem_mem _))]
      have hmap : (List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length) =
          (List.finRange (M - 1)).map (fun u : Fin (M - 1) => (b'[u.val + 1]'(by clear * - u hb'l; omega)).dF) :=
        List.map_congr_left (fun u _ => hb_u1_eq _ (hb'_sub _ (List.getElem_mem _)))
      rw [hmap]; cases b' with | nil => simp at hb'l; clear * - hb'l hM3; omega | cons a tl =>
        simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero]
        congr 1; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp at hb'l ⊢; clear * - hb'l; omega)
        intro i hi _; simp [List.getElem_cons_succ]
    have hsp_c : ((c_in[0]'(s5_lt0_len hclen hM3)).ops.filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum =
        s5ItemsU1 c_in := by
      cases c_in with | nil => simp at hclen; clear * - hclen hM3; omega | cons a tl =>
        simp only [s5ItemsU1, s5ItemU1, List.map_cons, List.sum_cons, List.getElem_cons_zero]
        congr 1; rw [hmap_fr, ← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp at hclen ⊢; clear * - hclen; omega)
        intro i hi _; simp [List.getElem_cons_succ, s5ItemU1]
    have htot : ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
        (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
          (fun op => decide (s5OpDF op = 1))).length)).sum =
        ebi'.sum + eci'.sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) => ((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length)).sum := by
      rw [hLsum ebi' hebl', hLsum eci' hecl', hmap_fr, hmap_fr, hmap_fr, hmap_fr, hmap_fr]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => by simp only [List.filter_append, List.length_append]; clear * - ; omega)
    rw [List.filter_append, List.length_append, htot]
    clear * - hms_df hsp_b hsp_c hebt' hect'; omega
  have hrun_core : ∀ (b' : List S5Item) (hb'l : b'.length = M) (hb'ms : (b' : Multiset S5Item) = (b_cur : Multiset S5Item))
      (hb'0 : b'[0]'(by clear * - hM3 hb'l; omega) = b_cur[0]'(s5_lt0_len hblen hM3))
      (di' ebi' eci' : List ℕ) (hdil' : di'.length = M - 1) (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1),
      d_00 + d_start + d_end + di'.sum = sr →
      (∀ i (hi : i < M - 1),
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je.val then d_end else 0) + ebi'[i]'(hebl'.symm ▸ hi) =
          (b'[i + 1]'(by clear * - hi hb'l; omega)).deg ∧
        2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js.val then d_start else 0) + eci'[i]'(hecl'.symm ▸ hi) =
          (c_in[i + 1]'(s5_lt_succ_len hclen hi)).deg) →
      eb0 + ebi'.sum = c₁ → ec0 + eci'.sum = b₁ →
      (∀ u : Fin (M - 1), 1 + ((b'[u.val + 1]'(by clear * - u hb'l; omega)).dF + (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).dF) +
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ (t - M) + q - 1) →
      ((eb0 + ec0) + (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length →
        ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (ebi'[u1.val]'(hebl'.symm ▸ u1.isLt) + eci'[u1.val]'(hecl'.symm ▸ u1.isLt)) +
            (((b'[u1.val + 1]'(by clear * - u1 hb'l; omega)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∧
          1 ≤ (ebi'[u2.val]'(hebl'.symm ▸ u2.isLt) + eci'[u2.val]'(hecl'.symm ▸ u2.isLt)) +
            (((b'[u2.val + 1]'(by clear * - u2 hb'l; omega)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length) →
      S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
    intro b' hb'l hb'ms hb'0 di' ebi' eci' hdil' hebl' hecl' hdt' hpt' hebt' hect' hcost' h2wu_ex
    have hb'_sub : ∀ it ∈ b', it ∈ b_cur := fun it hit => Multiset.mem_coe.mp (hb'ms ▸ Multiset.mem_coe.mpr hit)
    have hms_w : s5ItemsWMs b' = s5ItemsWMs b_cur := by simpa [s5ItemsWMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hb'ms
    have hms_be : s5ItemsBExt b' = s5ItemsBExt b_cur := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hb'ms
    have hms_ce : s5ItemsCExt b' = s5ItemsCExt b_cur := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hb'ms
    have hms_df : s5ItemsDF b' = s5ItemsDF b_cur := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hb'ms
    have hms_ds : s5ItemsDS b' = s5ItemsDS b_cur := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hb'ms
    have hu0_raw_eq : (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length =
        (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 := by
      rw [List.filter_append, List.length_append, hb'0, hb_u1_eq _ (List.getElem_mem _)]; rfl
    have hW0u0 : Dm - 2 ≤ (eb0 + ec0) +
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
      rw [hu0_raw_eq]; rcases hDm_hub with h | ⟨h, _⟩ <;> (clear * - h; omega)
    have hCap0' : Dm + max (Dm - 2)
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        (eb0 + ec0) +
        (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length +
        ((List.finRange (M - 1)).map (fun u : Fin (M - 1) =>
          (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
          (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
            (fun op => decide (s5OpDF op = 1))).length)).sum := by
      rw [hcap_sum b' hb'l hb'ms ebi' eci' hebl' hecl' hebt' hect', hu0_raw_eq]; exact hCap0
    have hO_ub : ∀ u : Fin (M - 1),
        let ops0 := ((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
        let u0_raw := (((b'[0]'(by clear * - hM3 hb'l; omega)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length
        let O0_eff := (ops0.map s5OpDF).sum + (max (Dm - 2) u0_raw - (Dm - 2))
        let opsu := ((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))
        (opsu.map s5OpDF).sum ≤ O0_eff + Dm ∨ ((opsu.map s5OpDF).sum ≤ O0_eff + Dm + 2 ∧ ∃ op ∈ opsu, s5OpDF op = 2) := by
      intro u ops0 u0_raw O0_eff opsu; left
      have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
      have hu_sp := hc_split _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - u hclen; omega))
      have hO0_eq : (ops0.map s5OpDF).sum = (((c_in[0]'(s5_lt0_len hclen hM3)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum := by
        dsimp only [ops0]; rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (hb'_sub _ (List.getElem_mem _)), zero_add]
      have hOu_eq : (opsu.map s5OpDF).sum = (((c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum := by
        dsimp only [opsu]; rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (hb'_sub _ (List.getElem_mem _)), zero_add]
      have hu0_eq : u0_raw = (b_cur[0]'(s5_lt0_len hblen hM3)).dF +
          ((c_in[0]'(s5_lt0_len hclen hM3)).ops.filter (fun op => decide (s5OpDF op = 1))).length := by
        dsimp only [u0_raw]; rw [List.filter_append, List.length_append, hb'0, hb_u1_eq _ (List.getElem_mem _)]
      rcases (hO_dom u).2 with hDm_b0 | hO_ok
      · rcases (hO_dom u).1 with hdom | ⟨_, hO0, _⟩
        · dsimp only [O0_eff]; rw [hO0_eq, hOu_eq, hu0_eq]; clear * - h0_sp hu_sp hDm_b0 hdom; omega
        · dsimp only [O0_eff]; rw [hOu_eq]; dsimp only [s5ItemO] at hO0; clear * - hO0; omega
      · dsimp only [O0_eff]; rw [hO0_eq, hOu_eq, hu0_eq]; simpa only [s5ItemO, S5Item.u1, s5ItemU1] using hO_ok
    rw [← hb'ms]
    exact s5_originA1_F3_box_core (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3 b' c_in hb'l hclen
        (fun it hit => hb_all it (hb'_sub it hit)) hc_all (fun it hit => hbd_b it (hb'_sub it hit)) hc_ops
        js je di' ebi' eci' hdil' hebl' hecl' hdt' (by rw [hb'0]; exact hb0_eq) hc0_eq hpt' hebt' hect' hjs_ne
        (by rw [hms_df]; exact hsum_f) hW0u0 hCap0' hO_ub hcost' (fun htight => by
          rcases h2wu_ex htight with ⟨u1, u2, hne, h1, h2⟩
          let pred : Fin (M - 1) → Bool := fun u =>
            decide (1 ≤ (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) +
              (((b'[u.val + 1]'(by clear * - u hb'l; omega)).ops ++ (c_in[u.val + 1]'(s5_lt_succ_len hclen u.isLt)).ops).filter
                (fun op => decide (s5OpDF op = 1))).length)
          have hnd : ((List.finRange (M - 1)).filter pred).Nodup := (List.nodup_finRange _).filter _
          rw [← List.toFinset_card_of_nodup hnd]
          have hsub : ({u1, u2} : Finset (Fin (M - 1))) ⊆ ((List.finRange (M - 1)).filter pred).toFinset := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and, pred, decide_eq_true_eq]
            rcases hx with rfl | rfl; exact h1; exact h2
          have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this)
        (by rw [hms_ds]; exact hd)
  by_cases hnot_tight : ¬ ((eb0 + ec0) + (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length ≤
        max (Dm - 2) (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length) ∨
      ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
        1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
          (((b_cur[u1.val + 1]'(s5_lt_succ_len hblen u1.isLt)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length ∧
        1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
          (((b_cur[u2.val + 1]'(s5_lt_succ_len hblen u2.isLt)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length
  · exact hrun_core b_cur hblen rfl rfl d_int eb_int ec_int hdil hebl hecl hd_tot hpt heb_tot hec_tot hcost_leB
      (fun htight => hnot_tight.resolve_left (fun h => h htight))
  · push Not at hnot_tight
    rcases hnot_tight with ⟨htight, hno2⟩
    have hu0_cur_eq : (((b_cur[0]'(s5_lt0_len hblen hM3)).ops ++ (c_in[0]'(s5_lt0_len hclen hM3)).ops).filter (fun op => decide (s5OpDF op = 1))).length =
        (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 := by
      rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; rfl
    have hDm_hub0 : Dm - 2 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 := by
      rcases hDm_hub with h | ⟨hge, hstr | ⟨u1, u2, hne, h1, h2⟩⟩
      · exact h
      · rw [hu0_cur_eq] at htight; clear * - htight hstr hDm3; omega
      · exfalso
        have h1' : 1 ≤ (eb_int[u1.val]'(hebl.symm ▸ u1.isLt) + ec_int[u1.val]'(hecl.symm ▸ u1.isLt)) +
            (((b_cur[u1.val + 1]'(s5_lt_succ_len hblen u1.isLt)).ops ++ (c_in[u1.val + 1]'(s5_lt_succ_len hclen u1.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
          rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; dsimp only [S5Item.u1, s5ItemU1] at h1; clear * - h1; omega
        have h2' : 1 ≤ (eb_int[u2.val]'(hebl.symm ▸ u2.isLt) + ec_int[u2.val]'(hecl.symm ▸ u2.isLt)) +
            (((b_cur[u2.val + 1]'(s5_lt_succ_len hblen u2.isLt)).ops ++ (c_in[u2.val + 1]'(s5_lt_succ_len hclen u2.isLt)).ops).filter (fun op => decide (s5OpDF op = 1))).length := by
          rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; dsimp only [S5Item.u1, s5ItemU1] at h2; clear * - h2; omega
        have := hno2 u1 u2 hne h1'; clear * - this h2'; omega
    have hW0z : eb0 + ec0 = 0 := by
      rw [hu0_cur_eq] at htight; clear * - htight hDm_hub0; omega
    have hclose_strict :
        (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 ∧
          (Dm - 1 ≤ (b_cur[0]'(s5_lt0 hblen hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) ≤
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) +
              ((b_cur[0]'(s5_lt0 hblen hM3)).dF + (c_in[0]'(s5_lt0 hclen hM3)).u1 - 1 - (Dm - 2)) + Dm)) →
        S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
      rintro ⟨hge1, hO_str⟩
      let u0_b := (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).u1 - 1
      exact s5_F3A_box_core_W0pos (u0_box := u0_b) (W0_box := 1) hM3 hp2 hpq hq3 hqt hMt1 hMpq hDm3
        b_cur c_in hblen hclen hb_all hc_all hbd_b hc_ops js je d_int eb_int ec_int hdil hebl hecl
        hd_tot hb0_eq hc0_eq hpt heb_tot hec_tot hjs_ne hsum_f
        (by dsimp only [u0_b]; clear * - hge1 hDm3; omega) le_rfl
        (by rw [hu0_cur_eq]; dsimp only [u0_b]; clear * - hW0z hge1 hDm3; omega)
        (by rw [hcap_sum b_cur hblen rfl eb_int ec_int hebl hecl heb_tot hec_tot]
            dsimp only [u0_b]; clear * - hCap0 hge1 hDm3; omega)
        (fun u => by
          left; dsimp only [u0_b]
          have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
          have hu_sp := hc_split _ (List.getElem_mem (l := c_in) (n := u.val + 1) (by clear * - u hclen; omega))
          have hO0_eq : ((((b_cur[0]'(s5_lt0 hblen hM3)).ops ++ (c_in[0]'(s5_lt0 hclen hM3)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum =
              s5ItemO (c_in[0]'(s5_lt0 hclen hM3)) := by
            rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (List.getElem_mem _), zero_add]; rfl
          have hOu_eq : ((((b_cur[u.val + 1]'(s5_succ_lt hblen u.isLt)).ops ++ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).ops).filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum =
              s5ItemO (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)) := by
            rw [List.filter_append, List.map_append, List.sum_append, hb_gt1_0 _ (List.getElem_mem _), zero_add]; rfl
          rw [hO0_eq, hOu_eq]
          rcases hO_str with hbdm | hO_u
          · rcases (hO_dom u).1 with hdom | ⟨_, hO0, _⟩
            · dsimp only [s5ItemO, S5Item.u1, s5ItemU1] at h0_sp hu_sp ⊢; clear * - h0_sp hu_sp hbdm hdom hDm3; omega
            · clear * - hO0; omega
          · exact hO_u u)
        hcost_leB hd
    have hDm_sum0 : Dm - 2 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
      have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
      dsimp only [S5Item.u1, s5ItemU1] at hDm_hub0; clear * - hDm_hub0 h0_sp; omega
    have hex_b : ∃ ub : Fin (M - 1), 1 ≤ eb_int[ub.val]'(hebl.symm ▸ ub.isLt) := by
      by_contra h0; push Not at h0
      have hz : eb_int.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; have := h0 ⟨i, by clear * - hi hebl; omega⟩; dsimp only at this; clear * - this; omega)
      clear * - hz heb_tot hW0z hc1; omega
    have hex_c : ∃ uc : Fin (M - 1), 1 ≤ ec_int[uc.val]'(hecl.symm ▸ uc.isLt) := by
      by_contra h0; push Not at h0
      have hz : ec_int.sum = 0 := List.sum_eq_zero (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩; have := h0 ⟨i, by clear * - hi hecl; omega⟩; dsimp only at this; clear * - this; omega)
      clear * - hz hec_tot hW0z hb1; omega
    rcases hex_b with ⟨u0, hu0_b⟩; rcases hex_c with ⟨uc, huc_c⟩
    have hu0_eq : uc = u0 := by
      by_contra hne; have := hno2 u0 uc (Ne.symm hne) (by clear * - hu0_b; omega); clear * - this huc_c; omega
    subst uc
    have hd_hub0 : d_00 + d_start + d_end = 0 := by
      by_contra hpos; rcases hxor_all (by clear * - hpos; omega) u0.val u0.isLt with h | h <;>
        (clear * - h hu0_b huc_c; omega)
    have hu0_uniq : ∀ v : Fin (M - 1), v ≠ u0 →
        eb_int[v.val]'(hebl.symm ▸ v.isLt) + ec_int[v.val]'(hecl.symm ▸ v.isLt) = 0 := fun v hv => by
      have := hno2 u0 v hv.symm (by clear * - hu0_b; omega); clear * - this; omega
    have hsum_only : ∀ (L : List ℕ) (hL : L.length = M - 1),
        (∀ v : Fin (M - 1), v ≠ u0 → L[v.val]'(by clear * - v hL; omega) = 0) →
        L.sum = L[u0.val]'(by clear * - u0 hL; omega) := fun L hL hz => by
      have hof : L = List.ofFn (fun k : Fin (M - 1) => L[k.val]'(by clear * - k hL; omega)) := by
        apply List.ext_getElem (by simp [hL]); intro i hi _; simp
      rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
      simp [Finset.sum_eq_zero (fun v hv => hz v (Finset.ne_of_mem_erase hv))]
    have heb_u0 : eb_int[u0.val]'(hebl.symm ▸ u0.isLt) = c₁ := by
      have h1 := hsum_only eb_int hebl (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
      clear * - h1 heb_tot hW0z; omega
    have hec_u0 : ec_int[u0.val]'(hecl.symm ▸ u0.isLt) = b₁ := by
      have h1 := hsum_only ec_int hecl (fun v hv => by have := hu0_uniq v hv; clear * - this; omega)
      clear * - h1 hec_tot hW0z; omega
    have hb0_3 : (b_cur[0]'(s5_lt0_len hblen hM3)).deg = 3 := by clear * - hb0_eq hd_hub0 hW0z; omega
    have hc0_3 : (c_in[0]'(s5_lt0_len hclen hM3)).deg = 3 := by clear * - hc0_eq hd_hub0 hW0z; omega
    have hds_z : d_start = 0 := by clear * - hd_hub0; omega
    have hde_z : d_end = 0 := by clear * - hd_hub0; omega
    have hpt0 : ∀ i (hi : i < M - 1),
        2 + d_int[i]'(hdil.symm ▸ hi) + eb_int[i]'(hebl.symm ▸ hi) = (b_cur[i + 1]'(s5_succ_lt hblen hi)).deg ∧
        2 + d_int[i]'(hdil.symm ▸ hi) + ec_int[i]'(hecl.symm ▸ hi) = (c_in[i + 1]'(s5_succ_lt hclen hi)).deg := fun i hi => by
      have := hpt i hi; simp only [hds_z, hde_z, ite_self, add_zero] at this; exact this
    have hsum_set : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length) (val : ℕ),
        (L.set idx val).sum + L[idx]'hidx = L.sum + val := by
      intro L; induction L with
      | nil => intro _ h; simp at h
      | cons a r ih =>
        intro idx hidx val; cases idx with
        | zero => simp; clear * - ; omega
        | succ k => have h := ih k (by simp at hidx; clear * - hidx; omega) val; simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]; clear * - h; omega
    have hsum0_v : ∀ (L : List S5Item) (hL : L.length = M) (v : Fin (M - 1)),
        (L[0]'(s5_lt0_len hL hM3)).dF + (L[v.val + 1]'(s5_lt_succ_len hL v.isLt)).dF ≤ s5ItemsDF L := fun L hL v => by
      cases L with
      | nil => simp at hL; clear * - hL hM3; omega
      | cons a tl =>
        simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
        have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := v.val) (by simp at hL; clear * - hL v; omega))); clear * - this; omega
    rcases hdom_or_strict with hb_dom | (hstr | h4b | h4c | ⟨hb_ge3, hE3, hCu3_dom⟩ | ⟨u1, u2, hne12, hu1d, hu2d⟩)
    · have hc1_eq1 : c₁ = 1 := by
        have hptu := hpt u0.val u0.isLt; have hle := hb_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hblen; omega))
        clear * - hptu hle hb0_3 heb_u0 hc1 hd_hub0; omega
      have hdi_u0_0 : d_int[u0.val]'(hdil.symm ▸ u0.isLt) = 0 := by
        have hptu := hpt u0.val u0.isLt; have hle := hb_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hblen; omega))
        clear * - hptu hle hb0_3 heb_u0 hc1_eq1 hd_hub0; omega
      have hC_clean_or :
          (((∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
              (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF) ∧
            Dm + 1 ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF ∧
            ((∃ z ∈ b_cur, z.deg = 2) → ∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg + 2)) ∨
          (∀ it ∈ c_in, it.deg ≤ (c_in[0]'(s5_lt0 hclen hM3)).deg) ∨
          ((b_cur[0]'(s5_lt0 hblen hM3)).deg = 3 →
            (c_in[0]'(s5_lt0 hclen hM3)).deg = 3 →
            c₁ = 1 → (t - M) + q - 1 < 3 + (s5ItemsDF b_cur - (b_cur[0]'(s5_lt0 hblen hM3)).dF) + (c_in[0]'(s5_lt0 hclen hM3)).dF) ∨
          ((∀ it ∈ b_cur, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
            ∀ u : Fin (M - 1), 3 ≤ (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).deg →
              (c_in[u.val + 1]'(s5_succ_lt hclen u.isLt)).dF ≤ (c_in[0]'(s5_lt0 hclen hM3)).dF)) ∨
          S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (b_cur : Multiset S5Item) (c_in : Multiset S5Item) := by
        rcases hC_tight with h | h | h | (hstr | h4b | h4c | h | ⟨u1, u2, hne12, hu1d, hu2d⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (hclose_strict hstr)
        · exfalso; clear * - h4b hb0_3; omega
        · exfalso; clear * - h4c hc0_3; omega
        · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
        · exfalso
          have h1 := hno2 u1 u2 hne12 (by rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; clear * - hu1d; omega)
          rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at h1; clear * - h1 hu2d; omega
      rcases hC_clean_or with hC_clean | hsol
      swap
      · exact hsol
      by_cases hv_z : ∃ v : Fin (M - 1), v ≠ u0 ∧ d_int[v.val]'(hdil.symm ▸ v.isLt) = 0
      · rcases hv_z with ⟨v, hv_ne, hv_di0⟩
        have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
        set b_sw := b_cur.swap (u0.val + 1) (v.val + 1)
        have hbsw_l : b_sw.length = M := by simp [b_sw, hblen]
        have hbsw_ms : (b_sw : Multiset S5Item) = (b_cur : Multiset S5Item) := Multiset.coe_eq_coe.mpr (List.swap_perm _ _ _)
        have hbsw_0 : b_sw[0]'(by clear * - hM3 hbsw_l; omega) = b_cur[0]'(s5_lt0_len hblen hM3) :=
          List.getElem_swap_of_ne (by clear * - ; omega) (by clear * - ; omega) _
        have hbsw_u0 : b_sw[u0.val + 1]'(by clear * - u0 hbsw_l; omega) = b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt) := by
          dsimp only [b_sw]; rw [List.getElem_swap_left]; rw [dif_pos (by clear * - v hblen; omega)]
        have hbsw_v : b_sw[v.val + 1]'(by clear * - v hbsw_l; omega) = b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt) := by
          dsimp only [b_sw]; rw [List.getElem_swap_right]; rw [dif_pos (by clear * - u0 hblen; omega)]
        have hbsw_o : ∀ i (hi : i < M), i ≠ u0.val + 1 → i ≠ v.val + 1 →
            b_sw[i]'(by clear * - hi hbsw_l; omega) = b_cur[i]'(by clear * - hi hblen; omega) := fun i hi h1 h2 =>
          List.getElem_swap_of_ne h1 h2 _
        set ebi' := (eb_int.set u0.val 0).set v.val 1
        have hebi'_l : ebi'.length = M - 1 := by simp [ebi', hebl]
        have hebi'_s : eb0 + ebi'.sum = c₁ := by
          have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) 0
          have h2 := hsum_set (eb_int.set u0.val 0) v.val (by simp [hebl]) 1
          have hget : (eb_int.set u0.val 0)[v.val]'(by simp [hebl]) = 0 := by
            rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
          rw [hget] at h2; dsimp only [ebi']; clear * - h1 h2 heb_tot heb_u0 hc1_eq1; omega
        have hbv2 : (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).deg = 2 := by
          have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv_ne; clear * - h hz hv_di0; omega
        have hbv_d2 : 2 * (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF ≤ s5ItemsDF b_cur + 1 := by
          rcases hb_d2 _ (List.getElem_mem _) hbv2 with h0 | ⟨w, hw_er, hzw⟩
          · clear * - h0; omega
          · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := b_cur) (n := v.val + 1) (by clear * - v hblen; omega)))
            have hsum := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
            rw [Multiset.coe_erase, Multiset.map_coe, Multiset.sum_coe] at hsum
            have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
            dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega
        have hB0_u0_v : (b_cur[0]'(s5_lt0_len hblen hM3)).dF +
            (b_cur[u0.val + 1]'(s5_lt_succ_len hblen u0.isLt)).dF +
            (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF ≤ s5ItemsDF b_cur := by
          have h1 : (b_cur.map S5Item.dF).sum = ∑ k : Fin M, (b_cur[k.val]'(by clear * - k hblen; omega)).dF := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hblen]); intro k hk _; simp
          dsimp only [s5ItemsDF]; rw [h1]
          let f0 : Fin M := ⟨0, by clear * - hM3; omega⟩
          let fu : Fin M := ⟨u0.val + 1, by clear * - u0; omega⟩
          let fv : Fin M := ⟨v.val + 1, by clear * - v; omega⟩
          have hne1 : f0 ≠ fu := fun h => by have := congrArg Fin.val h; simp [f0, fu] at this
          have hne2 : f0 ≠ fv := fun h => by have := congrArg Fin.val h; simp [f0, fv] at this
          have hne3 : fu ≠ fv := fun h => hne_val (by have := congrArg Fin.val h; simp [fu, fv] at this; clear * - this; omega)
          have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (b_cur[k.val]'(by clear * - k hblen; omega)).dF)
            (Finset.subset_univ ({f0, fu, fv} : Finset (Fin M)))
          rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at hle; dsimp only [f0, fu, fv] at hle; clear * - hle; omega
        have hC0_u0_v : (c_in[0]'(s5_lt0_len hclen hM3)).dF +
            (c_in[u0.val + 1]'(s5_lt_succ_len hclen u0.isLt)).dF +
            (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF ≤ s5ItemsDF c_in := by
          have h1 : (c_in.map S5Item.dF).sum = ∑ k : Fin M, (c_in[k.val]'(by clear * - k hclen; omega)).dF := by
            rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hclen]); intro k hk _; simp
          dsimp only [s5ItemsDF]; rw [h1]
          let f0 : Fin M := ⟨0, by clear * - hM3; omega⟩
          let fu : Fin M := ⟨u0.val + 1, by clear * - u0; omega⟩
          let fv : Fin M := ⟨v.val + 1, by clear * - v; omega⟩
          have hne1 : f0 ≠ fu := fun h => by have := congrArg Fin.val h; simp [f0, fu] at this
          have hne2 : f0 ≠ fv := fun h => by have := congrArg Fin.val h; simp [f0, fv] at this
          have hne3 : fu ≠ fv := fun h => hne_val (by have := congrArg Fin.val h; simp [fu, fv] at this; clear * - this; omega)
          have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (c_in[k.val]'(by clear * - k hclen; omega)).dF)
            (Finset.subset_univ ({f0, fu, fv} : Finset (Fin M)))
          rw [Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_pair hne3] at hle; dsimp only [f0, fu, fv] at hle; clear * - hle; omega
        have hcu10 : (c_in[0]'(s5_lt0_len hclen hM3)).u1 ≤ (c_in[0]'(s5_lt0_len hclen hM3)).dF := by
          have haux : ∀ (L : List S5Op), (∀ op ∈ L, 1 ≤ s5OpDF op) → (L.filter (fun op => decide (s5OpDF op = 1))).length ≤ s5OpsDF L := by
            intro L; induction L with | nil => intro _; simp [s5OpsDF] | cons a tl ih =>
              intro h; have h1 := h a (by simp); have h2 := ih (fun x hx => h x (by simp [hx]))
              simp only [s5OpsDF]; by_cases ha : s5OpDF a = 1
              · rw [List.filter_cons_of_pos (by simpa using ha), List.length_cons]; clear * - h1 h2; omega
              · rw [List.filter_cons_of_neg (by simpa using ha)]; clear * - h1 h2; omega
          exact haux _ (fun op hop => (hc_ops _ (List.getElem_mem _) op hop).1)
        have hno2_v := hno2 u0 v hv_ne.symm (by clear * - hu0_b; omega)
        rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at hno2_v
        have hbv_dF0 : (b_cur[v.val + 1]'(s5_lt_succ_len hblen v.isLt)).dF = 0 := by clear * - hno2_v; omega
        have hcv_u1_0 : ((c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).ops.filter (fun op => decide (s5OpDF op = 1))).length = 0 := by
          clear * - hno2_v; omega
        have hCv_O : Dm - 2 ≤ (b_cur[0]'(s5_lt0_len hblen hM3)).dF ∨
            (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF ≤
              (b_cur[0]'(s5_lt0_len hblen hM3)).dF + (c_in[0]'(s5_lt0_len hclen hM3)).dF + 2 := by
          rcases (hO_dom v).2 with h | h
          · exact Or.inl h
          · right
            have h0_sp := hc_split _ (List.getElem_mem (l := c_in) (n := 0) (by clear * - hM3 hclen; omega))
            have hv_sp := hc_split _ (List.getElem_mem (l := c_in) (n := v.val + 1) (by clear * - v hclen; omega))
            dsimp only [s5ItemO, S5Item.u1, s5ItemU1] at h hDm_hub0; clear * - h h0_sp hv_sp hcv_u1_0 hDm_hub0 hDm3; omega
        have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
        have hcost_sw : ∀ w : Fin (M - 1), 1 + ((b_sw[w.val + 1]'(by clear * - w hbsw_l; omega)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF) +
            (ebi'[w.val]'(by clear * - w hebi'_l; omega) + ec_int[w.val]'(hecl.symm ▸ w.isLt)) ≤ (t - M) + q - 1 := fun w => by
          by_cases hwu : w = u0
          · subst w; rw [hbsw_u0]; simp only [ebi', List.getElem_set_ne hne_val, List.getElem_set_self]
            have h := hcost_leB u0; clear * - h hbv_dF0; omega
          · by_cases hwv : w = v
            · subst w; rw [hbsw_v]; simp only [ebi', List.getElem_set_self]
              have hvz := hu0_uniq v hv_ne
              rcases (hO_dom v).1 with hCv | ⟨_, _, hCv2⟩
              · rcases hC_clean with ⟨_, hC0_lb, _⟩ | hc_dom | hlim_f | ⟨hb_ge3, _, _⟩
                · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hub_b hB0_u0_v hC0_u0_v hCv hC0_lb hvz; omega
                · have hb1_eq1 : b₁ = 1 := by
                    have h := hpt0 u0.val u0.isLt; have h2 := hc_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hclen; omega))
                    clear * - h h2 hc0_3 hec_u0 hb1; omega
                  rcases hCv_O with hB0_dm | hCv_le
                  · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_eq1 hc1_eq1 hDm3 hsum_f hCap_df hDm_sum0 hcu10 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv hvz hB0_dm; omega
                  · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_eq1 hc1_eq1 hDm3 hsum_f hCap_df hDm_sum0 hcu10 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv hvz hCv_le; omega
                · have hlim_lt := hlim_f hb0_3 hc0_3 hc1_eq1
                  clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv hvz hlim_lt; omega
                · exfalso; have := hb_ge3 _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega)); clear * - this hbv2; omega
              · clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hDm_ex hub_b hB0_u0_v hC0_u0_v hCv2 hvz; omega
            · have hne1 : w.val ≠ u0.val := fun h => hwu (Fin.ext h)
              have hne2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
              rw [hbsw_o (w.val + 1) (by clear * - w; omega) (by clear * - hne1; omega) (by clear * - hne2; omega)]
              simp only [ebi', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
              exact hcost_leB w
        exact hrun_core b_sw hbsw_l hbsw_ms hbsw_0 d_int ebi' ec_int hdil hebi'_l hecl hd_tot (fun i hi => by
            have h := hpt0 i hi; refine ⟨?_, (hpt i hi).2⟩
            simp only [hde_z, ite_self, add_zero]
            by_cases hiu : i = u0.val
            · subst hiu; rw [hbsw_u0]; simp only [ebi', List.getElem_set_ne hne_val, List.getElem_set_self]
              clear * - hdi_u0_0 hbv2; omega
            · by_cases hiv : i = v.val
              · subst hiv; rw [hbsw_v]; simp only [ebi', List.getElem_set_self]
                have hu := hpt0 u0.val u0.isLt; clear * - hu hdi_u0_0 hv_di0 heb_u0 hc1_eq1; omega
              · rw [hbsw_o (i + 1) (by clear * - hi; omega) (by clear * - hiu; omega) (by clear * - hiv; omega)]
                simp only [ebi', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]; exact h.1)
          hebi'_s hec_tot hcost_sw (fun _ => ⟨u0, v, hv_ne.symm, by clear * - hec_u0 hb1; omega,
            by simp only [ebi', List.getElem_set_self]; clear * - ; omega⟩)
      · push Not at hv_z
        have hdi_all1 : ∀ v : Fin (M - 1), v ≠ u0 → d_int[v.val]'(hdil.symm ▸ v.isLt) = 1 := fun v hv => by
          have hpos : 1 ≤ d_int[v.val]'(hdil.symm ▸ v.isLt) := Nat.pos_of_ne_zero (hv_z v hv)
          have h := hpt0 v.val v.isLt; have hz := hu0_uniq v hv
          have hle := hb_dom _ (List.getElem_mem (n := v.val + 1) (by clear * - v hblen; omega))
          clear * - hpos h hz hle hb0_3; omega
        by_cases hb1_ge2 : 2 ≤ b₁
        · let v : Fin (M - 1) := if u0.val = 0 then ⟨1, by clear * - hM3; omega⟩ else ⟨0, by clear * - hM3; omega⟩
          have hv_ne : v ≠ u0 := fun h => by
            have := congrArg Fin.val h; dsimp only [v] at this
            split_ifs at this with h0 <;> (dsimp only at this; clear * - this h0; omega)
          have hne_val : v.val ≠ u0.val := fun h => hv_ne (Fin.ext h)
          have hv_di1 : d_int[v.val]'(hdil.symm ▸ v.isLt) = 1 := hdi_all1 v hv_ne
          set di' := (d_int.set u0.val 1).set v.val 0
          set ebi' := (eb_int.set u0.val 0).set v.val 1
          set eci' := (ec_int.set u0.val (b₁ - 1)).set v.val 1
          have hdi'_s : di'.sum = d_int.sum := by
            have h1 := hsum_set d_int u0.val (by clear * - u0 hdil; omega) 1
            have h2 := hsum_set (d_int.set u0.val 1) v.val (by simp [hdil]) 0
            have hg : (d_int.set u0.val 1)[v.val]'(by simp [hdil]) = 1 := by rw [List.getElem_set_ne (Ne.symm hne_val)]; exact hv_di1
            rw [hg] at h2; dsimp only [di']; clear * - h1 h2 hdi_u0_0; omega
          have hebi'_s : eb0 + ebi'.sum = c₁ := by
            have h1 := hsum_set eb_int u0.val (by clear * - u0 hebl; omega) 0
            have h2 := hsum_set (eb_int.set u0.val 0) v.val (by simp [hebl]) 1
            have hg : (eb_int.set u0.val 0)[v.val]'(by simp [hebl]) = 0 := by
              rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
            rw [hg] at h2; dsimp only [ebi']; clear * - h1 h2 heb_tot heb_u0 hc1_eq1; omega
          have heci'_s : ec0 + eci'.sum = b₁ := by
            have h1 := hsum_set ec_int u0.val (by clear * - u0 hecl; omega) (b₁ - 1)
            have h2 := hsum_set (ec_int.set u0.val (b₁ - 1)) v.val (by simp [hecl]) 1
            have hg : (ec_int.set u0.val (b₁ - 1))[v.val]'(by simp [hecl]) = 0 := by
              rw [List.getElem_set_ne (Ne.symm hne_val)]; have := hu0_uniq v hv_ne; clear * - this; omega
            rw [hg] at h2; dsimp only [eci']; clear * - h1 h2 hec_tot hec_u0 hb1_ge2; omega
          have hcost_sh : ∀ w : Fin (M - 1), 1 + ((b_cur[w.val + 1]'(s5_lt_succ_len hblen w.isLt)).dF + (c_in[w.val + 1]'(s5_lt_succ_len hclen w.isLt)).dF) +
              (ebi'[w.val]'(by simp [ebi', hebl]) + eci'[w.val]'(by simp [eci', hecl])) ≤ (t - M) + q - 1 := fun w => by
            by_cases hwu : w = u0
            · subst w; simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
              have h := hcost_leB u0; clear * - h heb_u0 hec_u0 hc1_eq1 hb1_ge2; omega
            · by_cases hwv : w = v
              · subst w; simp only [ebi', eci', List.getElem_set_self]
                have h3pq : 3 * ((t - p) + q) ≥ p + q + t := by clear * - hpq hqt; omega
                have hB0_v := hsum0_v b_cur hblen v
                have hC0_v := hsum0_v c_in hclen v
                have hcv_3 : 3 ≤ (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).deg := by
                  have h := hpt0 v.val v.isLt; clear * - h hv_di1; omega
                have hsr_m2 : sr = M - 2 := by
                  have hdis : d_int.sum = M - 2 := by
                    have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil.symm ▸ k.isLt)) := by
                      apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
                    rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0), hdi_u0_0, zero_add]
                    rw [Finset.sum_congr rfl (fun k hk => hdi_all1 k (Finset.ne_of_mem_erase hk))]; simp; clear * - hM3; omega
                  clear * - hd_tot hd_hub0 hdis; omega
                rcases hC_clean with ⟨hCu3, _, _⟩ | hc_dom | hlim_f | ⟨_, _, hCu3⟩
                · have hC_le := hCu3 v hcv_3
                  clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_ge2 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hub_b hsr_m2 hB0_v hC0_v hC_le; omega
                · exfalso; have h := hpt0 u0.val u0.isLt; have hle := hc_dom _ (List.getElem_mem (n := u0.val + 1) (by clear * - u0 hclen; omega))
                  clear * - h hle hc0_3 hec_u0 hb1_ge2; omega
                · have hlim_lt := hlim_f hb0_3 hc0_3 hc1_eq1
                  have hCv : (c_in[v.val + 1]'(s5_lt_succ_len hclen v.isLt)).dF ≤ (c_in[0]'(s5_lt0_len hclen hM3)).dF + Dm := by
                    rcases (hO_dom v).1 with h | ⟨hd2, _, _⟩
                    · exact h
                    · exfalso; clear * - hcv_3 hd2; omega
                  clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_ge2 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hDm_ex hub_b hsr_m2 hB0_v hC0_v hCv hlim_lt; omega
                · have hC_le := hCu3 v hcv_3
                  clear * - hM3 hp2 hpq hq3 hqt hMt1 hb1_ge2 hc1_eq1 hDm3 hsum_f h3pq hCap_df hDm_sum0 hub_b hsr_m2 hB0_v hC0_v hC_le; omega
              · have hne1 : w.val ≠ u0.val := fun h => hwu (Fin.ext h)
                have hne2 : w.val ≠ v.val := fun h => hwv (Fin.ext h)
                simp only [ebi', eci', List.getElem_set_ne (Ne.symm hne2), List.getElem_set_ne (Ne.symm hne1)]
                exact hcost_leB w
          exact hrun_core b_cur hblen rfl rfl di' ebi' eci' (by simp [di', hdil]) (by simp [ebi', hebl]) (by simp [eci', hecl])
            (by clear * - hd_tot hdi'_s; omega) (fun i hi => by
              have h := hpt0 i hi; simp only [hds_z, hde_z, ite_self, add_zero]
              by_cases hiu : i = u0.val
              · subst hiu; simp only [di', ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]
                clear * - h hdi_u0_0 heb_u0 hec_u0 hc1_eq1 hb1_ge2; omega
              · by_cases hiv : i = v.val
                · subst hiv; have hvz := hu0_uniq v hv_ne
                  simp only [di', ebi', eci', List.getElem_set_self]; clear * - h hvz hv_di1; omega
                · simp only [di', ebi', eci', List.getElem_set_ne (Ne.symm hiv), List.getElem_set_ne (Ne.symm hiu)]; exact h)
            hebi'_s heci'_s hcost_sh (fun _ => ⟨u0, v, hv_ne.symm,
              by simp only [ebi', eci', List.getElem_set_ne hne_val, List.getElem_set_self]; clear * - hb1_ge2; omega,
              by simp only [ebi', eci', List.getElem_set_self]; clear * - ; omega⟩)
        · exfalso
          have hb1_eq1 : b₁ = 1 := by clear * - hb1 hb1_ge2; omega
          exact hna3 ⟨fun it hit => by
              rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
              cases i with | zero => exact hb0_3 | succ j =>
                have hj := hpt0 j (by clear * - hi hblen; omega)
                by_cases hju : j = u0.val
                · subst hju; clear * - hj hdi_u0_0 heb_u0 hc1_eq1; omega
                · have h1 := hdi_all1 ⟨j, by clear * - hi hblen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  have hz := hu0_uniq ⟨j, by clear * - hi hblen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  dsimp only at h1 hz; clear * - hj h1 hz; omega,
            fun it hit => by
              rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
              cases i with | zero => exact hc0_3 | succ j =>
                have hj := hpt0 j (by clear * - hi hclen; omega)
                by_cases hju : j = u0.val
                · subst hju; clear * - hj hdi_u0_0 hec_u0 hb1_eq1; omega
                · have h1 := hdi_all1 ⟨j, by clear * - hi hclen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  have hz := hu0_uniq ⟨j, by clear * - hi hclen; omega⟩ (fun he => hju (congrArg Fin.val he))
                  dsimp only at h1 hz; clear * - hj h1 hz; omega,
            by
              have hdis : d_int.sum = M - 2 := by
                have hof : d_int = List.ofFn (fun k : Fin (M - 1) => d_int[k.val]'(hdil.symm ▸ k.isLt)) := by
                  apply List.ext_getElem (by simp [hdil]); intro i hi _; simp
                rw [congrArg List.sum hof, List.sum_ofFn, ← Finset.add_sum_erase _ _ (Finset.mem_univ u0), hdi_u0_0, zero_add]
                rw [Finset.sum_congr rfl (fun k hk => hdi_all1 k (Finset.ne_of_mem_erase hk))]; simp; clear * - hM3; omega
              clear * - hd_tot hd_hub0 hdis; omega, hb1_eq1, hc1_eq1⟩
    · exact hclose_strict hstr
    · exfalso; clear * - h4b hb0_3; omega
    · exfalso; clear * - h4c hc0_3; omega
    · rcases s5_F3A_dmge3_close_alloc_bge3_shift hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 b_cur c_in hblen hclen
          hCap_df hDm_ex hub_b d_int eb_int ec_int hdil hebl hecl hd_tot hds_z hde_z js je hpt0 heb_tot hec_tot
          hsum_f hcost_leB u0 hu0_uniq heb_u0 hec_u0 hb_ge3 hE3 hCu3_dom with
        ⟨di', ebi', eci', hdi'_l, hebi'_l, heci'_l, hdt', hpt', hebt', hect', hcost', u1, u2, hne12, h1, h2⟩
      exact hrun_core b_cur hblen rfl rfl di' ebi' eci' hdi'_l hebi'_l heci'_l hdt' hpt' hebt' hect' hcost'
        (fun _ => ⟨u1, u2, hne12, by clear * - h1; omega, by clear * - h2; omega⟩)
    · exfalso
      have h1 := hno2 u1 u2 hne12 (by rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)]; clear * - hu1d; omega)
      rw [List.filter_append, List.length_append, hb_u1_eq _ (List.getElem_mem _)] at h1; clear * - h1 hu2d; omega


private lemma s5_F3A_dmge3_br1_run_c {d M p q t sr b₁ c₁ Dm ds de : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hb2 : ∀ it ∈ bf, 2 ≤ it.deg) (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hc2 : ∀ it ∈ cf, 2 ≤ it.deg) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hDm_hub : (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∨
      ((∃ y ∈ cf, Dm ≤ s5ItemO y) ∧ (∀ y ∈ cf, 0 < s5ItemO y → 3 ≤ y.deg ∧ Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF + y.u1)))
    (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr_c : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (bf[1]'(s5_lt1_len hbfl hM3)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
        (bf[2]'(by clear * - hM3 hbfl; omega)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg))
    (hbr1_hub : Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF ∨
      ((∀ w ∈ cf, 3 ≤ w.deg → w.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF) ∧
        Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF + (cf[0]'(s5_lt0 hcfl hM3)).u1))
    (hc0_ok : ∀ u : Fin (M - 1), (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF ≤
      (cf[0]'(s5_lt0 hcfl hM3)).dF + Dm ∨
      ((cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).deg = 2 ∧
        s5ItemO (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)) = 0 ∧
        2 * (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF + Dm ≤ s5ItemsDF cf + 1))
    (js je : Fin (M - 1)) (di ebi eci : List ℕ) (hdil : di.length = M - 1) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (hpt : ∀ i (hi : i < M - 1),
      2 + di[i]'(hdil.symm ▸ hi) + (if i = je.val then de else 0) + ebi[i]'(hebl.symm ▸ hi) = (bf[i + 1]'(s5_succ_lt hbfl hi)).deg ∧
      2 + di[i]'(hdil.symm ▸ hi) + (if i = js.val then ds else 0) + eci[i]'(hecl.symm ▸ hi) = (cf[i + 1]'(s5_succ_lt hcfl hi)).deg)
    (u : Fin (M - 1))
    (hu_gt : (t - M) + q - 1 < 1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) +
      (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)))
    (hWu_le : 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2)
    (hB_le : (bf[0]'(s5_lt0_len hbfl hM3)).dF + (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF ≤ s5ItemsDF bf)
    (hcu3 : 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg)
    (hCu_ge : (cf[0]'(s5_lt0_len hcfl hM3)).dF ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF)
    (hneed : ∀ d00'' ds'' de'' eb0'' ec0'' (ebi'' eci'' : List ℕ)
      (hebl'' : ebi''.length = M - 1) (hecl'' : eci''.length = M - 1), d00'' + ds'' + de'' ≤ sr →
      3 + d00'' + ds'' + eb0'' = (bf[0]'(s5_lt0_len hbfl hM3)).deg →
      2 + ebi''[u.val]'(by clear * - u hebl''; omega) ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg →
      eb0'' + ebi''.sum = c₁ → ec0'' + eci''.sum = b₁ →
      (0 < d00'' + ds'' + de'' → ebi''[u.val]'(by clear * - u hebl''; omega) = 0 ∨ eci''[u.val]'(by clear * - u hecl''; omega) = 0) →
      3 + d00'' + de'' + ec0'' = (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg →
      2 + eci''[u.val]'(by clear * - u hecl''; omega) ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg →
      1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).dF) +
        (ebi''[u.val]'(by clear * - u hebl''; omega) + eci''[u.val]'(by clear * - u hecl''; omega)) ≤ (t - M) + q - 1)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hsum_dF2 : ∀ (L : List S5Item) (hL : L.length = M) (i j : Fin M), i ≠ j →
      (L[i.val]'(by clear * - i hL; omega)).dF + (L[j.val]'(by clear * - j hL; omega)).dF ≤ s5ItemsDF L := fun L hL i j hij => by
    have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro k hk _; simp
    dsimp only [s5ItemsDF]; rw [h1]
    have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
      (Finset.subset_univ ({i, j} : Finset (Fin M)))
    rw [Finset.sum_pair hij] at hle; exact hle
  have hc_sp : ∀ it ∈ cf, it.dF = it.u1 + s5ItemO it :=
    fun it hit => s5Item_dF_eq_u1_add_O it (fun op hop => (hcf_ops it hit op hop).1)
  have hO_from_max : ∀ (z : S5Item) (hz : z ∈ cf) (B0_v : ℕ),
      (∀ w ∈ cf, 0 < s5ItemO w → 3 ≤ w.deg ∧ Dm - 2 ≤ B0_v + w.u1) →
      Dm - 2 ≤ B0_v + z.u1 → (∀ w ∈ cf, 3 ≤ w.deg → w.dF ≤ z.dF) →
      ∀ w ∈ cf, s5ItemO w ≤ s5ItemO z + (max (Dm - 2) (B0_v + z.u1) - (Dm - 2)) + Dm := fun z hz B0_v hOu1 hzu1 hzmax w hw => by
    by_cases hO0 : s5ItemO w = 0
    · rw [hO0]; omega
    · have hwp := hOu1 w hw (by clear * - hO0; omega)
      have hle := hzmax w hw hwp.1
      have hspw := hc_sp w hw; have hspz := hc_sp z hz
      clear * - hwp hle hspw hspz hzu1; omega
  rcases s5_hub_swap_c_xor bf cf hM3 hbfl hcfl hb2 hbf0 hc2 hcf0 hs1 hs2 hsr_c u hcu3 with
    ⟨d00'', ds'', de'', js'', je'', di'', ebi'', eci'', eb0'', ec0'', hdil'', hebl'', hecl'',
     hcswl, hcswms, hcsw0, hcswk, hcswo, hdt'', hb0e'', hc0e'', hpt'', hebt'', hect'', hne'', hxor''⟩
  set c_sw := cf.swap 0 (u.val + 1)
  change ∀ i (hi : i < M - 1),
      2 + di''[i]'(hdil''.symm ▸ hi) + (if i = je''.val then de'' else 0) + ebi''[i]'(hebl''.symm ▸ hi) =
        (bf[i + 1]'(s5_succ_lt hbfl hi)).deg ∧
      2 + di''[i]'(hdil''.symm ▸ hi) + (if i = js''.val then ds'' else 0) + eci''[i]'(hecl''.symm ▸ hi) =
        (c_sw[i + 1]'(s5_succ_lt hcswl hi)).deg at hpt''
  have hms_c : s5ItemsCMs c_sw = s5ItemsCMs cf := by simpa [s5ItemsCMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbc)) hcswms
  have hms_be : s5ItemsBExt c_sw = s5ItemsBExt cf := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcswms
  have hms_ce : s5ItemsCExt c_sw = s5ItemsCExt cf := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcswms
  have hms_df : s5ItemsDF c_sw = s5ItemsDF cf := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcswms
  have hms_ds : s5ItemsDS c_sw = s5ItemsDS cf := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcswms
  have hms_u1 : s5ItemsU1 c_sw = s5ItemsU1 cf := by simpa [s5ItemsU1] using congrArg (fun m : Multiset S5Item => (m.map S5Item.u1).sum) hcswms
  have hcsw_sub : ∀ it ∈ c_sw, it ∈ cf := fun it hit => Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)
  have hcb_sw : ∀ v : Fin (M - 1), 1 + ((bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF + (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF) +
      (ebi''[v.val]'(by clear * - v hebl''; omega) + eci''[v.val]'(by clear * - v hecl''; omega)) ≤ (t - M) + q - 1 := fun v => by
    by_cases hvu : v = u
    · subst v; rw [hcswk]; have hptu := hpt'' u.val u.isLt; rw [hcswk] at hptu
      exact hneed d00'' ds'' de'' eb0'' ec0'' ebi'' eci'' hebl'' hecl'' (by clear * - hdt''; omega) hb0e'' (by clear * - hptu; omega) hebt'' hect'' (fun hp => hxor'' hp u.val u.isLt)
        (by rw [← hcsw0]; exact hc0e'') (by clear * - hptu; omega)
    · rw [hcswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
      have hbv := hsum_dF2 bf hbfl ⟨u.val + 1, by clear * - u; omega⟩ ⟨v.val + 1, by clear * - v; omega⟩ (fun h => hvu (Fin.ext (by simpa using congrArg Fin.val h)).symm)
      have hcv := hsum_dF2 cf hcfl ⟨u.val + 1, by clear * - u; omega⟩ ⟨v.val + 1, by clear * - v; omega⟩ (fun h => hvu (Fin.ext (by simpa using congrArg Fin.val h)).symm)
      dsimp only at hbv hcv
      have hebv := List.le_sum_of_mem (List.getElem_mem (l := ebi'') (n := v.val) (by clear * - v hebl''; omega))
      have hecv := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := v.val) (by clear * - v hecl''; omega))
      exact s5_dm2_swap_v_ne (D_tot := s5ItemsDF bf + s5ItemsDF cf) hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 (by clear * - hsum_f; omega) (Or.inl ⟨hu_gt, hWu_le⟩) (by clear * - hbv hcv; omega) (by clear * - hebv hecv hebt'' hect''; omega) (fun hM3_eq => by
        by_cases hdp : 0 < d00'' + ds'' + de''
        · rcases hxor'' hdp v.val v.isLt with hz | hz <;> (left; clear * - hz hebv hecv hebt'' hect'' hb1 hc1; omega)
        · by_cases hE2 : b₁ = 1 ∧ c₁ = 1; · exact Or.inr hE2
          left; by_contra hge
          have hptv := hpt'' v.val v.isLt; have hptu := hpt'' u.val u.isLt
          have hb_le := hb_dom _ (List.getElem_mem (n := v.val + 1) (by clear * - v hbfl; omega))
          have hc_le : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg ≤ (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt)).deg := by
            rw [hcswk, hcswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
            exact hc_dom _ (List.getElem_mem _)
          have hecu0 : eci''[u.val]'(by clear * - u hecl''; omega) = 0 := by
            have hof : eci'' = List.ofFn (fun k : Fin (M - 1) => eci''[k.val]'(by clear * - k hecl''; omega)) := by
              apply List.ext_getElem (by simp [hecl'']); intro i hi _; simp
            have h2s : eci''[v.val]'(by clear * - v hecl''; omega) + eci''[u.val]'(by clear * - u hecl''; omega) ≤ eci''.sum := by
              rw [congrArg List.sum hof, List.sum_ofFn]
              have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => eci''[k.val]'(by clear * - k hecl''; omega)) (Finset.subset_univ ({v, u} : Finset (Fin (M - 1))))
              rw [Finset.sum_pair hvu] at hle; exact hle
            clear * - h2s hge hebv hecv hebt'' hect''; omega
          have hdi_u : di''[u.val]'(by clear * - u hdil''; omega) ≤ sr := by
            have := List.le_sum_of_mem (List.getElem_mem (l := di'') (n := u.val) (by clear * - u hdil''; omega)); clear * - this hdt''; omega
          have hds0 : ds'' = 0 := by clear * - hdp; omega
          have hde0 : de'' = 0 := by clear * - hdp; omega
          simp only [hds0, hde0, ite_self] at hptv hptu
          clear * - hge hebv hecv hebt'' hect'' hdp hptv hptu hb0e'' hb_le hc_le hecu0 hdi_u hM3_eq hsrc hb1 hc1 hE2; omega)
  have hDm_csw0 : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1 := by
    rw [hcsw0]
    by_cases hnb0 : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF
    · clear * - hnb0; omega
    · rcases hDm_hub with h | ⟨⟨yO, hyO_in, hyO_dm⟩, hOu1⟩
      · exact (hnb0 h).elim
      · rcases hbr1_hub with h | ⟨hmax0, _⟩
        · exact (hnb0 h).elim
        · have hyO_p := hOu1 yO hyO_in (by clear * - hyO_dm hDm3; omega)
          have hyO_df : Dm + 1 ≤ yO.dF := by have := hc_sp yO hyO_in; clear * - this hyO_dm hyO_p hnb0 hDm3; omega
          have hcu_df : Dm + 1 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF := by
            have := hmax0 yO hyO_in hyO_p.1; clear * - this hyO_df hCu_ge; omega
          by_cases hOz : s5ItemO (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) = 0
          · have := hc_sp _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hOz hcu_df hDm3; omega
          · exact (hOu1 _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)) (by clear * - hOz; omega)).2
  have hO_sw : ∀ v : Fin (M - 1), ((c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + Dm ∨
      ((c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg = 2 ∧
        s5ItemO (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)) = 0 ∧
        2 * (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF + Dm ≤ s5ItemsDF c_sw + 1)) ∧
      (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨ s5ItemO (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)) ≤
        s5ItemO (c_sw[0]'(s5_lt0_len hcswl hM3)) +
        (max (Dm - 2) ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1) - (Dm - 2)) + Dm) := fun v => by
    refine ⟨by
        rw [hcsw0, hms_df]; by_cases hvu : v = u
        · subst v; rw [hcswk]; exact Or.inl (by clear * - hCu_ge; omega)
        · rw [hcswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
          rcases hc0_ok v with h | h2
          · exact Or.inl (by clear * - h hCu_ge; omega)
          · exact Or.inr h2, ?_⟩
    rcases hDm_hub with h | ⟨_, hOu1⟩
    · exact Or.inl h
    · rcases hbr1_hub with h | ⟨hmax0, _⟩
      · exact Or.inl h
      · right; rw [hcsw0]
        have hcu_u1 : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).u1 := by
          rw [← hcsw0]; exact hDm_csw0
        exact hO_from_max _ (List.getElem_mem _) _ hOu1 hcu_u1
          (fun w hw hw3 => by have := hmax0 w hw hw3; clear * - this hCu_ge; omega)
          _ (hcsw_sub _ (List.getElem_mem _))
  have hna3' : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ c_sw, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨h1, h2, h3, h4, h5⟩; exact hna3 ⟨h1, fun it hit => h2 it (Multiset.mem_coe.mp (hcswms.symm ▸ Multiset.mem_coe.mpr hit)), h3, h4, h5⟩
  rw [← hcswms]
  exact s5_F3A_dmge3_close_alloc (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf c_sw hbfl hcswl
      hbf_all (fun it hit => hcf_all it (hcsw_sub it hit)) hbf_op1 (fun it hit => hcf_ops it (hcsw_sub it hit))
      hbf_d2
      (by have h1 := hCap0.1
          have h2 := hCap0.2 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)) _
            (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := 0) (by clear * - hM3 hcswl; omega)))
          rw [hms_u1]; clear * - h1 h2 hDm3; omega)
      (by rw [hms_df]; exact hCap_df)
      (by rw [hms_df]; exact hDm_ex) hO_sw
      (Or.inr (Or.inr (Or.inl (fun hb03 hcsw03 _ => by
        rw [hcsw0] at hcsw03 ⊢
        have hptu_o := hpt u.val u.isLt
        have hbu_le3 := hb_dom _ (List.getElem_mem (n := u.val + 1) (by clear * - u hbfl; omega))
        have heb_le1 : ebi[u.val]'(hebl.symm ▸ u.isLt) ≤ 1 := by clear * - hptu_o hbu_le3 hb03; omega
        have hec_le1 : eci[u.val]'(hecl.symm ▸ u.isLt) ≤ 1 := by clear * - hptu_o hcsw03; omega
        clear * - hu_gt heb_le1 hec_le1 hB_le; omega))))
      (Or.inl hb_dom) hub_b hna3' js'' je'' di'' ebi'' eci'' hdil'' hebl'' hecl'' (Or.inl hDm_csw0) hdt'' hb0e'' hc0e'' hpt''
      hebt'' hect'' hne'' hxor'' (by rw [hms_df]; exact hsum_f) hcb_sw (by rw [hms_ds]; exact hd)


private lemma s5_F3A_dmge3_br1_run_b {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hb2 : ∀ it ∈ bf, 2 ≤ it.deg) (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hc2 : ∀ it ∈ cf, 2 ≤ it.deg) (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg)
    (hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hDm_hub : (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∨
      ((∃ y ∈ cf, Dm ≤ s5ItemO y) ∧ (∀ y ∈ cf, 0 < s5ItemO y → 3 ≤ y.deg ∧ Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF + y.u1)))
    (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrb : sr + 3 ≤ M + b₁) (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr_b : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (cf[1]'(s5_lt1_len hcfl hM3)).deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg ∧
        (cf[2]'(by clear * - hM3 hcfl; omega)).deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg))
    (hbr1_hub : Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF ∨
      ((∀ w ∈ cf, 3 ≤ w.deg → w.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF) ∧
        Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF + (cf[0]'(s5_lt0 hcfl hM3)).u1))
    (hDm_hub0 : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).u1)
    (hO_dom_c0 : ∀ (B0_v : ℕ), (bf[0]'(s5_lt0_len hbfl hM3)).dF ≤ B0_v →
      ∀ u : Fin (M - 1), ((cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤
        (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm ∨
        ((cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = 2 ∧
          s5ItemO (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) = 0 ∧
          2 * (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF + Dm ≤ s5ItemsDF cf + 1)) ∧
        (Dm - 2 ≤ B0_v ∨ s5ItemO (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) ≤
          s5ItemO (cf[0]'(s5_lt0_len hcfl hM3)) +
          (max (Dm - 2) (B0_v + (cf[0]'(s5_lt0_len hcfl hM3)).u1) - (Dm - 2)) + Dm))
    (ebi eci : List ℕ) (hebl : ebi.length = M - 1) (hecl : eci.length = M - 1)
    (u : Fin (M - 1))
    (hu_gt : (t - M) + q - 1 < 1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) +
      (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)))
    (hWu_le : 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2)
    (hbu3 : 3 ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg)
    (hBu_gt : (bf[0]'(s5_lt0_len hbfl hM3)).dF < (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF)
    (hneed : ∀ d00' ds' de' eb0' ec0' (ebi' eci' : List ℕ)
      (hebl' : ebi'.length = M - 1) (hecl' : eci'.length = M - 1), d00' + ds' + de' ≤ sr →
      3 + d00' + de' + ec0' = (cf[0]'(s5_lt0_len hcfl hM3)).deg →
      2 + eci'[u.val]'(hecl'.symm ▸ u.isLt) ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg →
      eb0' + ebi'.sum = c₁ → ec0' + eci'.sum = b₁ →
      (0 < d00' + ds' + de' → ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 ∨ eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0) →
      3 + d00' + ds' + eb0' = (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg →
      2 + ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg →
      1 + ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) +
        (ebi'[u.val]'(hebl'.symm ▸ u.isLt) + eci'[u.val]'(hecl'.symm ▸ u.isLt)) ≤ (t - M) + q - 1)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hsum_dF2 : ∀ (L : List S5Item) (hL : L.length = M) (i j : Fin M), i ≠ j →
      (L[i.val]'(by clear * - i hL; omega)).dF + (L[j.val]'(by clear * - j hL; omega)).dF ≤ s5ItemsDF L := fun L hL i j hij => by
    have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro k hk _; simp
    dsimp only [s5ItemsDF]; rw [h1]
    have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
      (Finset.subset_univ ({i, j} : Finset (Fin M)))
    rw [Finset.sum_pair hij] at hle; exact hle
  have hc_sp : ∀ it ∈ cf, it.dF = it.u1 + s5ItemO it :=
    fun it hit => s5Item_dF_eq_u1_add_O it (fun op hop => (hcf_ops it hit op hop).1)
  have hO_from_max : ∀ (z : S5Item) (hz : z ∈ cf) (B0_v : ℕ),
      (∀ w ∈ cf, 0 < s5ItemO w → 3 ≤ w.deg ∧ Dm - 2 ≤ B0_v + w.u1) →
      Dm - 2 ≤ B0_v + z.u1 → (∀ w ∈ cf, 3 ≤ w.deg → w.dF ≤ z.dF) →
      ∀ w ∈ cf, s5ItemO w ≤ s5ItemO z + (max (Dm - 2) (B0_v + z.u1) - (Dm - 2)) + Dm := fun z hz B0_v hOu1 hzu1 hzmax w hw => by
    by_cases hO0 : s5ItemO w = 0
    · rw [hO0]; omega
    · have hwp := hOu1 w hw (by clear * - hO0; omega)
      have hle := hzmax w hw hwp.1
      have hspw := hc_sp w hw; have hspz := hc_sp z hz
      clear * - hwp hle hspw hspz hzu1; omega
  rcases s5_hub_swap_b_xor bf cf hM3 hbfl hcfl hb2 hbf0 hc2 hcf0 hs1 hs2 hsr_b u hbu3 with
    ⟨d00', ds', de', js', je', di', ebi', eci', eb0', ec0', hdil', hebl', hecl',
     hbswl, hbswms, hbsw0, hbswk, hbswo, hdt', hb0e', hc0e', hpt', hebt', hect', hne', hxor'⟩
  set b_sw := bf.swap 0 (u.val + 1)
  change ∀ i (hi : i < M - 1),
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = je'.val then de' else 0) + ebi'[i]'(hebl'.symm ▸ hi) =
        (b_sw[i + 1]'(s5_succ_lt hbswl hi)).deg ∧
      2 + di'[i]'(hdil'.symm ▸ hi) + (if i = js'.val then ds' else 0) + eci'[i]'(hecl'.symm ▸ hi) =
        (cf[i + 1]'(s5_succ_lt hcfl hi)).deg at hpt'
  have hms_w : s5ItemsWMs b_sw = s5ItemsWMs bf := by simpa [s5ItemsWMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbswms
  have hms_be : s5ItemsBExt b_sw = s5ItemsBExt bf := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbswms
  have hms_ce : s5ItemsCExt b_sw = s5ItemsCExt bf := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbswms
  have hms_df : s5ItemsDF b_sw = s5ItemsDF bf := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbswms
  have hms_ds : s5ItemsDS b_sw = s5ItemsDS bf := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbswms
  have hbsw_sub : ∀ it ∈ b_sw, it ∈ bf := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
  have hcb_sw : ∀ v : Fin (M - 1), 1 + ((b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).dF + (cf[v.val + 1]'(s5_lt_succ_len hcfl v.isLt)).dF) +
      (ebi'[v.val]'(hebl'.symm ▸ v.isLt) + eci'[v.val]'(hecl'.symm ▸ v.isLt)) ≤ (t - M) + q - 1 := fun v => by
    by_cases hvu : v = u
    · subst v; rw [hbswk]; have hptu := hpt' u.val u.isLt; rw [hbswk] at hptu
      exact hneed d00' ds' de' eb0' ec0' ebi' eci' hebl' hecl' (by clear * - hdt'; omega) hc0e' (by clear * - hptu; omega) hebt' hect' (fun hp => hxor' hp u.val u.isLt)
        (by rw [← hbsw0]; exact hb0e') (by clear * - hptu; omega)
    · rw [hbswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
      have hbv := hsum_dF2 bf hbfl ⟨u.val + 1, by clear * - u; omega⟩ ⟨v.val + 1, by clear * - v; omega⟩ (fun h => hvu (Fin.ext (by simpa using congrArg Fin.val h)).symm)
      have hcv := hsum_dF2 cf hcfl ⟨u.val + 1, by clear * - u; omega⟩ ⟨v.val + 1, by clear * - v; omega⟩ (fun h => hvu (Fin.ext (by simpa using congrArg Fin.val h)).symm)
      dsimp only at hbv hcv
      have hebv := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := v.val) (by clear * - v hebl'; omega))
      have hecv := List.le_sum_of_mem (List.getElem_mem (l := eci') (n := v.val) (by clear * - v hecl'; omega))
      exact s5_dm2_swap_v_ne (D_tot := s5ItemsDF bf + s5ItemsDF cf) hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 (by clear * - hsum_f; omega) (Or.inl ⟨hu_gt, hWu_le⟩) (by clear * - hbv hcv; omega) (by clear * - hebv hecv hebt' hect'; omega) (fun hM3_eq => by
        by_cases hdp : 0 < d00' + ds' + de'
        · rcases hxor' hdp v.val v.isLt with hz | hz <;> (left; clear * - hz hebv hecv hebt' hect' hb1 hc1; omega)
        · by_cases hE2 : b₁ = 1 ∧ c₁ = 1; · exact Or.inr hE2
          left; by_contra hge
          have hptv := hpt' v.val v.isLt; have hptu := hpt' u.val u.isLt
          have hc_le := hc_dom _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcfl; omega))
          have hb_le : (b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt)).deg ≤ (b_sw[u.val + 1]'(s5_lt_succ_len hbswl u.isLt)).deg := by
            rw [hbswk, hbswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hvu (Fin.ext (by clear * - h; omega)))]
            exact hb_dom _ (List.getElem_mem _)
          have hebu0 : ebi'[u.val]'(hebl'.symm ▸ u.isLt) = 0 := by
            have hof : ebi' = List.ofFn (fun k : Fin (M - 1) => ebi'[k.val]'(hebl'.symm ▸ k.isLt)) := by
              apply List.ext_getElem (by simp [hebl']); intro i hi _; simp
            have h2s : ebi'[v.val]'(hebl'.symm ▸ v.isLt) + ebi'[u.val]'(hebl'.symm ▸ u.isLt) ≤ ebi'.sum := by
              rw [congrArg List.sum hof, List.sum_ofFn]
              have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin (M - 1) => ebi'[k.val]'(hebl'.symm ▸ k.isLt)) (Finset.subset_univ ({v, u} : Finset (Fin (M - 1))))
              rw [Finset.sum_pair hvu] at hle; exact hle
            clear * - h2s hge hebv hecv hebt' hect'; omega
          have hdi_u : di'[u.val]'(hdil'.symm ▸ u.isLt) ≤ sr := by
            have := List.le_sum_of_mem (List.getElem_mem (l := di') (n := u.val) (by clear * - u hdil'; omega)); clear * - this hdt'; omega
          have hds0 : ds' = 0 := by clear * - hdp; omega
          have hde0 : de' = 0 := by clear * - hdp; omega
          simp only [hds0, hde0, ite_self] at hptv hptu
          clear * - hge hebv hecv hebt' hect' hdp hptv hptu hc0e' hc_le hb_le hebu0 hdi_u hM3_eq hsrb hb1 hc1 hE2; omega)
  have hna3' : ¬ ((∀ it ∈ b_sw, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨h1, h2, h3, h4, h5⟩; exact hna3 ⟨fun it hit => h1 it (Multiset.mem_coe.mp (hbswms.symm ▸ Multiset.mem_coe.mpr hit)), h2, h3, h4, h5⟩
  rw [← hbswms]
  exact s5_F3A_dmge3_close_alloc (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 b_sw cf hbswl hcfl
      (fun it hit => hbf_all it (hbsw_sub it hit)) hcf_all (fun it hit => hbf_op1 it (hbsw_sub it hit)) hcf_ops
      (fun z hz hz2 => by
        rcases hbf_d2 z (hbsw_sub z hz) hz2 with h0 | ⟨w, hw_er, hzw⟩
        · exact Or.inl h0
        · exact Or.inr ⟨w, Multiset.mem_coe.mp (by rw [← Multiset.coe_erase, hbswms, Multiset.coe_erase]; exact Multiset.mem_coe.mpr hw_er), hzw⟩)
      (by have h1 := hCap0.1
          have h2 := hCap0.2 _ (hbsw_sub _ (List.getElem_mem (l := b_sw) (n := 0) (by clear * - hM3 hbswl; omega))) _
            (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega))
          rw [hms_df]; clear * - h1 h2 hDm3; omega)
      (by rw [hms_df]; exact hCap_df) hDm_ex
      (fun v => by rw [hbsw0]; exact hO_dom_c0 _ (by clear * - hBu_gt; omega) v)
      (Or.inr (Or.inl hc_dom))
      (Or.inr (Or.inl ⟨by rw [hbsw0]; clear * - hDm_hub0 hBu_gt hDm3; omega, by
        rcases hDm_hub with h | ⟨_, hOu1⟩
        · exact Or.inl (by rw [hbsw0]; clear * - h hBu_gt hDm3; omega)
        · rcases hbr1_hub with h | ⟨hmax0, hu10⟩
          · exact Or.inl (by rw [hbsw0]; clear * - h hBu_gt hDm3; omega)
          · right; intro v
            have hle := hO_from_max _ (List.getElem_mem (n := 0) (by clear * - hM3 hcfl; omega)) _
              hOu1 hu10 hmax0 _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcfl; omega))
            rw [hbsw0]; clear * - hle hu10 hBu_gt hDm3; omega⟩))
      (by rw [hms_df]; exact hub_b) hna3'
      js' je' di' ebi' eci' hdil' hebl' hecl' (Or.inl (by rw [hbsw0]; clear * - hDm_hub0 hBu_gt; omega)) hdt' hb0e' hc0e' hpt' hebt' hect' hne' hxor'
      (by rw [hms_df]; exact hsum_f) hcb_sw (by rw [hms_ds]; exact hd)


private lemma s5_F3A_terminal_Dmge3_br1 {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hDm_hub : (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∨
      ((∃ y ∈ cf, Dm ≤ s5ItemO y) ∧ (∀ y ∈ cf, 0 < s5ItemO y → 3 ≤ y.deg ∧ Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF + y.u1)))
    (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hbr1 : (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF ∨
      ((∀ w ∈ cf, 3 ≤ w.deg → w.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF) ∧
        Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF + (cf[0]'(s5_lt0 hcfl hM3)).u1)) ∧
      (∀ u : Fin (M - 1), (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF ≤
        (cf[0]'(s5_lt0 hcfl hM3)).dF + Dm ∨
        ((cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).deg = 2 ∧
          s5ItemO (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)) = 0 ∧
          2 * (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF + Dm ≤ s5ItemsDF cf + 1)))
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
  have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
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
  have hsum_dF2 : ∀ (L : List S5Item) (hL : L.length = M) (i j : Fin M), i ≠ j →
      (L[i.val]'(by clear * - i hL; omega)).dF + (L[j.val]'(by clear * - j hL; omega)).dF ≤ s5ItemsDF L := fun L hL i j hij => by
    have h1 : (L.map S5Item.dF).sum = ∑ k : Fin M, (L[k.val]'(by clear * - k hL; omega)).dF := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro k hk _; simp
    dsimp only [s5ItemsDF]; rw [h1]
    have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin M => (L[k.val]'(by clear * - k hL; omega)).dF)
      (Finset.subset_univ ({i, j} : Finset (Fin M)))
    rw [Finset.sum_pair hij] at hle; exact hle
  have h2D_b2 : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 2 →
      2 * (bf[i]'(by clear * - hi hbfl; omega)).dF ≤ s5ItemsDF bf + 1 := fun i hi hd2 => by
    rcases hbf_d2 _ (List.getElem_mem _) hd2 with h0 | ⟨w, hw_er, hzw⟩
    · omega
    · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := bf) (n := i) (by clear * - hi hbfl; omega)))
      have hsum := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
      rw [Multiset.coe_erase, Multiset.map_coe, Multiset.sum_coe] at hsum
      have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
      dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega
  have hsr_c : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (bf[1]'(s5_lt1_len hbfl hM3)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
        (bf[2]'(by clear * - hM3 hbfl; omega)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg) :=
    ⟨hsr, fun h3 => ⟨by clear * - hsrb h3; omega, by clear * - hsrc h3; omega, hb_dom _ (List.getElem_mem _), hb_dom _ (List.getElem_mem _)⟩⟩
  have hsr_b : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (cf[1]'(s5_lt1_len hcfl hM3)).deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg ∧
        (cf[2]'(by clear * - hM3 hcfl; omega)).deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg) :=
    ⟨hsr, fun h3 => ⟨by clear * - hsrb h3; omega, by clear * - hsrc h3; omega, hc_dom _ (List.getElem_mem _), hc_dom _ (List.getElem_mem _)⟩⟩
  have hc_sp : ∀ it ∈ cf, it.dF = it.u1 + s5ItemO it :=
    fun it hit => s5Item_dF_eq_u1_add_O it (fun op hop => (hcf_ops it hit op hop).1)
  have hO_from_max : ∀ (z : S5Item) (hz : z ∈ cf) (B0_v : ℕ),
      (∀ w ∈ cf, 0 < s5ItemO w → 3 ≤ w.deg ∧ Dm - 2 ≤ B0_v + w.u1) →
      Dm - 2 ≤ B0_v + z.u1 → (∀ w ∈ cf, 3 ≤ w.deg → w.dF ≤ z.dF) →
      ∀ w ∈ cf, s5ItemO w ≤ s5ItemO z + (max (Dm - 2) (B0_v + z.u1) - (Dm - 2)) + Dm := fun z hz B0_v hOu1 hzu1 hzmax w hw => by
    by_cases hO0 : s5ItemO w = 0
    · rw [hO0]; omega
    · have hwp := hOu1 w hw (by clear * - hO0; omega)
      have hle := hzmax w hw hwp.1
      have hspw := hc_sp w hw; have hspz := hc_sp z hz
      clear * - hwp hle hspw hspz hzu1; omega
  rcases hbr1 with ⟨hbr1_hub, hc0_ok⟩
  have hDm_hub0 : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).u1 := by
    rcases hbr1_hub with h | ⟨_, h⟩ <;> (clear * - h; omega)
  have hO_dom_c0 : ∀ (B0_v : ℕ), (bf[0]'(s5_lt0_len hbfl hM3)).dF ≤ B0_v →
      ∀ u : Fin (M - 1), ((cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤
        (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm ∨
        ((cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = 2 ∧
          s5ItemO (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) = 0 ∧
          2 * (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF + Dm ≤ s5ItemsDF cf + 1)) ∧
        (Dm - 2 ≤ B0_v ∨ s5ItemO (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) ≤
          s5ItemO (cf[0]'(s5_lt0_len hcfl hM3)) +
          (max (Dm - 2) (B0_v + (cf[0]'(s5_lt0_len hcfl hM3)).u1) - (Dm - 2)) + Dm) := fun B0_v hB0_le u => by
    refine ⟨hc0_ok u, ?_⟩
    rcases hDm_hub with h | ⟨_, hOu1⟩
    · exact Or.inl (by clear * - h hB0_le; omega)
    · rcases hbr1_hub with h | ⟨hmax0, hu10⟩
      · exact Or.inl (by clear * - h hB0_le; omega)
      · exact Or.inr (hO_from_max _ (List.getElem_mem _) B0_v
          (fun w hw hO => ⟨(hOu1 w hw hO).1, by have := (hOu1 w hw hO).2; clear * - this hB0_le; omega⟩)
          (by clear * - hu10 hB0_le; omega) hmax0 _ (List.getElem_mem _))
  rcases s5_diag_originA1_dom bf cf hM3 hbfl hcfl hbpw hb2 hbf0 hcpw hc2 hcf0 hs1 hs2
      (by rcases hsr with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr ⟨h, by clear * - h hsrb; omega, by clear * - h hsrc; omega⟩)) with
    ⟨d00, ds, de, js, je, di, ebi, eci, eb0, ec0, hdil, hebl, hecl,
     hdt, hb0e, hc0e, hpt, hebt, hect, hne, hxor, hdom_d00, hW_le2, _⟩
  by_cases hid_ok : ∀ u : Fin (M - 1),
      1 + ((bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF + (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF) +
        (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ (t - M) + q - 1
  · exact s5_F3A_dmge3_close_alloc (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf cf hbfl hcfl
      hbf_all hcf_all hbf_op1 hcf_ops hbf_d2
      (by have h1 := hCap0.1
          have h2 := hCap0.2 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)) _
            (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega))
          clear * - h1 h2 hDm3; omega)
      hCap_df hDm_ex (hO_dom_c0 _ le_rfl)
      (Or.inr (Or.inl hc_dom)) (Or.inl hb_dom)
      hub_b hna3 js je di ebi eci hdil hebl hecl (Or.inl hDm_hub0) hdt hb0e hc0e hpt hebt hect hne hxor hsum_f hid_ok hd
  · push Not at hid_ok; rcases hid_ok with ⟨u, hu_gt⟩
    let Bu := (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).dF; let B0 := (bf[0]'(s5_lt0_len hbfl hM3)).dF
    let Cu := (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF; let C0 := (cf[0]'(s5_lt0_len hcfl hM3)).dF
    have hB_le : B0 + Bu ≤ s5ItemsDF bf := hsum_dF bf hbfl u
    have hC_le : C0 + Cu ≤ s5ItemsDF cf := hsum_dF cf hcfl u
    have hR_lb : M + 2 * s5ItemsDF bf + 2 * s5ItemsDF cf + 2 * b₁ + 2 * c₁ ≤ 3 * ((t - M) + q - 1) + 1 := by
      clear * - hM3 hpq hq3 hqt hMt1 hsum_f; omega
    have hWu_le : 2 * (ebi[u.val]'(hebl.symm ▸ u.isLt) + eci[u.val]'(hecl.symm ▸ u.isLt)) ≤ b₁ + c₁ + 2 := by
      have h1 := List.le_sum_of_mem (List.getElem_mem (l := ebi) (n := u.val) (by clear * - u hebl; omega))
      have h2 := List.le_sum_of_mem (List.getElem_mem (l := eci) (n := u.val) (by clear * - u hecl; omega))
      have h3 := hW_le2 u.val u.isLt; clear * - h1 h2 h3 hebt hect; omega
    have hDm_B0_C0 : Dm - 2 ≤ B0 ∨ Dm ≤ C0 := by
      rcases hDm_hub with h | ⟨⟨y, hy_in, hy_dm⟩, hOu1⟩
      · exact Or.inl h
      · rcases hbr1_hub with h | ⟨hmax0, _⟩
        · exact Or.inl h
        · right
          have hy3 := (hOu1 y hy_in (by clear * - hy_dm hDm3; omega)).1
          have hy_sp := hc_sp y hy_in
          have h1 := hmax0 y hy_in hy3
          have h2 := hc_sp _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega))
          clear * - hy_dm hy_sp h1 h2; omega
    have hrun_b := s5_F3A_dmge3_br1_run_b (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf cf hbfl hcfl
      hbf_all hcf_all hb2 hbf0 hc2 hcf0 hb_dom hc_dom hbf_op1 hcf_ops hbf_d2 hDm_hub hCap0 hCap_df hDm_ex
      hs1 hs2 hsum_f hsrb hub_b hna3 hsr_b hbr1_hub hDm_hub0 hO_dom_c0 ebi eci hebl hecl u hu_gt hWu_le (hd := hd)
    have hrun_c := s5_F3A_dmge3_br1_run_c (d := d) (ds := ds) (de := de)
      hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf cf hbfl hcfl
      hbf_all hcf_all hb2 hbf0 hc2 hcf0 hb_dom hc_dom hbf_op1 hcf_ops hbf_d2 hDm_hub hCap0 hCap_df hDm_ex
      hs1 hs2 hsum_f hsrc hub_b hna3 hsr_c hbr1_hub hc0_ok js je di ebi eci hdil hebl hecl hpt u hu_gt hWu_le hB_le (hd := hd)
    have hCu_ub_or := hc0_ok u
    by_cases hbu2 : (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg = 2
    · have hB2u := h2D_b2 (u.val + 1) (by clear * - u; omega) hbu2
      have hptu := hpt u.val u.isLt
      have heb0_u : ebi[u.val]'(hebl.symm ▸ u.isLt) = 0 := by clear * - hptu hbu2; omega
      have hcu3 : 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg := by
        by_contra hlt
        have hcu2 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = 2 := by
          have := hc2 _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hlt; omega
        have hec0_u : eci[u.val]'(hecl.symm ▸ u.isLt) = 0 := by clear * - hptu hcu2; omega
        rcases hCu_ub_or with hCu_ub | ⟨_, _, hCu2⟩
        · clear * - hu_gt heb0_u hec0_u hB2u hB_le hCap_df hC_le hCu_ub hub_b hR_lb hM3 hb1 hc1 hDm3; omega
        · clear * - hu_gt heb0_u hec0_u hB2u hB_le hCap_df hC_le hCu2 hub_b hR_lb hM3 hb1 hc1 hDm3; omega
      have hCu_ub : Cu ≤ C0 + Dm := hCu_ub_or.resolve_right (fun ⟨hd2, _, _⟩ => by clear * - hd2 hcu3; omega)
      have hwu_u := s5_F3A_dm2_wu_deg2 hM3 hb1 hc1 bf cf hbfl hcfl hbpw hcpw hsrc
        js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt hebt hect hne hdom_d00 hW_le2 u hbu2
      have hCu_gt : C0 < Cu := by
        set R := (t - M) + q - 1; set wc := eci[u.val]'(hecl.symm ▸ u.isLt)
        have hgt_c : R < 1 + (Bu + Cu) + wc := by clear * - hu_gt heb0_u; omega
        have hwc_le : wc ≤ b₁ := by have := hwu_u.2.2; clear * - this heb0_u; omega
        have h2wc : 2 * wc ≤ b₁ + c₁ + 2 := by clear * - hWu_le heb0_u; omega
        by_cases h3 : M = 3
        · have h3w : 2 * wc ≤ b₁ + c₁ := by have := hwu_u.1 h3; clear * - this heb0_u; omega
          clear * - h3 hgt_c h3w hwc_le hB2u hB_le hCap_df hC_le hCu_ub hDm_ex hub_b hR_lb hb1 hc1 hDm3; omega
        · by_cases h4 : M = 4
          · have h4w : 2 * wc ≤ b₁ + c₁ + 1 := by have := hwu_u.2.1 h4; clear * - this heb0_u; omega
            clear * - h4 hgt_c h4w hwc_le hB2u hB_le hCap_df hC_le hCu_ub hDm_ex hub_b hR_lb hb1 hc1 hDm3; omega
          · have h5 : 5 ≤ M := by clear * - hM3 h3 h4; omega
            clear * - h5 hgt_c h2wc hwc_le hB2u hB_le hCap_df hC_le hCu_ub hDm_ex hub_b hR_lb hb1 hc1 hDm3; omega
      exact hrun_c hcu3 (by clear * - hCu_gt; omega) (fun _ _ _ _ _ ebi'' eci'' hebl'' hecl'' _ _ hpt_b _ hect'' _ _ _ => by
        have heb0'' : ebi''[u.val]'(by clear * - u hebl''; omega) = 0 := by clear * - hpt_b hbu2; omega
        have hcle := List.le_sum_of_mem (List.getElem_mem (l := eci'') (n := u.val) (by clear * - u hecl''; omega))
        set R := (t - M) + q - 1; set wc := eci[u.val]'(hecl.symm ▸ u.isLt)
        set wc' := eci''[u.val]'(by clear * - u hecl''; omega)
        have hgt_c : R < 1 + (Bu + Cu) + wc := by clear * - hu_gt heb0_u; omega
        have hwc_le : wc ≤ b₁ := by have := hwu_u.2.2; clear * - this heb0_u; omega
        have hwc'_le : wc' ≤ b₁ := by clear * - hcle hect''; omega
        have h2wc : 2 * wc ≤ b₁ + c₁ + 2 := by clear * - hWu_le heb0_u; omega
        suffices h : 1 + (Bu + C0) + wc' ≤ R by clear * - h heb0''; omega
        by_cases h3 : M = 3
        · have h3w : 2 * wc ≤ b₁ + c₁ := by have := hwu_u.1 h3; clear * - this heb0_u; omega
          clear * - h3 hgt_c h3w hwc_le hwc'_le hB2u hB_le hCap_df hC_le hCu_ub hCu_gt hDm_ex hub_b hR_lb hb1 hc1 hDm3; omega
        · by_cases h4 : M = 4
          · have h4w : 2 * wc ≤ b₁ + c₁ + 1 := by have := hwu_u.2.1 h4; clear * - this heb0_u; omega
            clear * - h4 hgt_c h4w hwc_le hwc'_le hB2u hB_le hCap_df hC_le hCu_ub hCu_gt hDm_ex hub_b hR_lb hb1 hc1 hDm3; omega
          · have h5 : 5 ≤ M := by clear * - hM3 h3 h4; omega
            clear * - h5 hgt_c h2wc hwc_le hwc'_le hB2u hB_le hCap_df hC_le hCu_ub hCu_gt hDm_ex hub_b hR_lb hb1 hc1 hDm3; omega)
    · have hbu3 : 3 ≤ (bf[u.val + 1]'(s5_lt_succ_len hbfl u.isLt)).deg := by
        have := hb2 _ (List.getElem_mem (l := bf) (n := u.val + 1) (by clear * - u hbfl; omega)); clear * - this hbu2; omega
      by_cases hcu2 : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = 2
      · have hptu := hpt u.val u.isLt
        have hec0_u : eci[u.val]'(hecl.symm ▸ u.isLt) = 0 := by clear * - hptu hcu2; omega
        have hwu_c := s5_F3A_dm2_wu_deg2 hM3 hc1 hb1 cf bf hcfl hbfl hcpw hbpw hsrb
          je js di eci ebi hdil hecl hebl (by clear * - hdt; omega) hc0e hb0e
          (fun i hi => ⟨(hpt i hi).2, (hpt i hi).1⟩) hect hebt (fun a b => (hne b a).symm)
          (fun hp i hi => by have := hdom_d00 hp i hi; clear * - this; omega)
          (fun i hi => by have := hW_le2 i hi; clear * - this; omega) u hcu2
        have hDm_or : Dm - 2 ≤ B0 ∨ Cu + Dm ≤ s5ItemsDF cf := by
          rcases hDm_hub with h | ⟨⟨y, hy_in, hy_dm⟩, hOu1⟩
          · exact Or.inl h
          · right
            have hy_p := hOu1 y hy_in (by clear * - hy_dm hDm3; omega)
            rcases List.getElem_of_mem hy_in with ⟨ky, hky, rfl⟩
            have hne_ky : (⟨u.val + 1, by clear * - u; omega⟩ : Fin M) ≠ ⟨ky, by clear * - hky hcfl; omega⟩ := by
              intro he; have hval : u.val + 1 = ky := by simpa using congrArg Fin.val he
              have hdeg_eq : (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = (cf[ky]'hky).deg := by congr 2
              have hy3 := hy_p.1; clear * - hdeg_eq hy3 hcu2; omega
            have hpair := hsum_dF2 cf hcfl ⟨u.val + 1, by clear * - u; omega⟩ ⟨ky, by clear * - hky hcfl; omega⟩ hne_ky
            dsimp only at hpair
            have hsp_y := hc_sp _ (List.getElem_mem (n := ky) (by clear * - hky hcfl; omega))
            clear * - hpair hsp_y hy_dm; omega
        set R := (t - M) + q - 1; set wb := ebi[u.val]'(hebl.symm ▸ u.isLt)
        have hgt_b : R < 1 + (Bu + Cu) + wb := by clear * - hu_gt hec0_u; omega
        have hwb_le : wb ≤ c₁ := by have := hwu_c.2.2; clear * - this hec0_u; omega
        have h2wb : 2 * wb ≤ b₁ + c₁ + 2 := by clear * - hWu_le hec0_u; omega
        have h3wb : M = 3 → 2 * wb ≤ b₁ + c₁ := fun h3 => by have := hwu_c.1 h3; clear * - this hec0_u; omega
        have h4wb : M = 4 → 2 * wb ≤ b₁ + c₁ + 1 := fun h4 => by have := hwu_c.2.1 h4; clear * - this hec0_u; omega
        have hBu_gt : B0 < Bu := by
          by_contra hle
          rcases hCu_ub_or with hCu_ub | ⟨_, _, hCu2⟩
          · have hle_B := s5_dmge3_c2_bule_cost_le hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f
              hCap_df (by clear * - hle; omega) hB_le hCu_ub hC_le hDm_ex hDm_or (by clear * - hub_b; omega)
              hwb_le h3wb h4wb h2wb
            clear * - hgt_b hle_B; omega
          · by_cases h3 : M = 3
            · have := h3wb h3; clear * - h3 hgt_b hle hB_le hCu2 hC_le hDm_ex hub_b this hwb_le hR_lb hb1 hc1 hDm3; linarith
            · by_cases h4 : M = 4
              · have := h4wb h4; clear * - h4 hgt_b hle hB_le hCu2 hC_le hDm_ex hub_b this hwb_le hR_lb hb1 hc1 hDm3; linarith
              · have h5 : 5 ≤ M := by clear * - hM3 h3 h4; omega
                clear * - h5 hgt_b hle hB_le hCu2 hC_le hDm_ex hub_b h2wb hwb_le hR_lb hb1 hc1 hDm3; linarith
        exact hrun_b hbu3 hBu_gt (fun _ _ _ _ _ ebi' eci' hebl' hecl' _ _ hpt_c hebt' _ _ _ _ => by
          have hec0' : eci'[u.val]'(hecl'.symm ▸ u.isLt) = 0 := by clear * - hpt_c hcu2; omega
          have hble := List.le_sum_of_mem (List.getElem_mem (l := ebi') (n := u.val) (by clear * - u hebl'; omega))
          have hle_sw := s5_dmge3_c2_bugt_swap_le (wb' := ebi'[u.val]'(hebl'.symm ▸ u.isLt))
            hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f
            hCap_df hBu_gt hB_le hC_le hDm_ex
            (hCu_ub_or.elim (fun h => Or.inl ⟨h, hDm_or⟩) (fun h => Or.inr h.2.2))
            (by clear * - hub_b; omega) hwb_le (by clear * - hble hebt'; omega) h3wb h4wb h2wb hgt_b
          clear * - hle_sw hec0'; omega)
      · have hcu3 : 3 ≤ (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg := by
          have := hc2 _ (List.getElem_mem (l := cf) (n := u.val + 1) (by clear * - u hcfl; omega)); clear * - this hcu2; omega
        have hCu_ub : Cu ≤ C0 + Dm := hCu_ub_or.resolve_right (fun ⟨hd2, _, _⟩ => by clear * - hd2 hcu3; omega)
        exact s5_F3A_dmge3_br1_both3 hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 bf cf hbfl hcfl hb_dom hc_dom
          hCap_df hDm_ex hsum_f hsrc hsrb hub_b js je di ebi eci hdil hebl hecl hdt hb0e hc0e hpt hebt hect
          hxor hdom_d00 hW_le2 u hu_gt hB_le hC_le hR_lb hWu_le hDm_B0_C0 hbu3 hcu3 hCu_ub hrun_b hrun_c


private lemma s5_F3A_terminal_Dmge3_br2 {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hMt1 : M + 1 ≤ t) (hMpq : M ≤ p + q - 2) (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(s5_lt0 hbfl hM3)).dF < it.dF → (bf[0]'(s5_lt0 hbfl hM3)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred hcfl hM3)).deg)
    (hcf_gap : ∀ it ∈ cf, 3 ≤ it.deg → ((cf[0]'(s5_lt0 hcfl hM3)).dF + Dm < it.dF ∨
      (¬ (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∧ (cf[0]'(s5_lt0 hcfl hM3)).dF < it.dF)) →
      (cf[0]'(s5_lt0 hcfl hM3)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred hbfl hM3)).deg)
    (hDm_hub : (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∨
      ((∃ y ∈ cf, Dm ≤ s5ItemO y) ∧ (∀ y ∈ cf, 0 < s5ItemO y → 3 ≤ y.deg ∧ Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF + y.u1)))
    (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (hcf_dom_ex : ∀ it ∈ cf, (∃ w ∈ cf, 3 ≤ w.deg ∧ it.dF ≤ w.dF + Dm) ∨
      (it.deg = 2 ∧ s5ItemO it = 0 ∧ 2 * it.dF + Dm ≤ s5ItemsDF cf + 1))
    (hcf_d2_top : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF + Dm ∨
      (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
      (s5ItemO z = 0 ∧ 2 * z.dF + Dm ≤ s5ItemsDF cf + 1))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hbr1 : ¬ ((Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF ∨
      ((∀ w ∈ cf, 3 ≤ w.deg → w.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF) ∧
        Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF + (cf[0]'(s5_lt0 hcfl hM3)).u1)) ∧
      (∀ u : Fin (M - 1), (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF ≤
        (cf[0]'(s5_lt0 hcfl hM3)).dF + Dm ∨
        ((cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).deg = 2 ∧
          s5ItemO (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)) = 0 ∧
          2 * (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF + Dm ≤ s5ItemsDF cf + 1))))
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
  have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
  have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
  have hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) (by clear * - hi; omega)
  have hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) (by clear * - hi; omega)
  have hb_lb : ∀ it ∈ bf, (bf[M - 1]'(by clear * - hM3 hbfl; omega)).deg ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM3 hbfl; omega)
  have hc_lb : ∀ it ∈ cf, (cf[M - 1]'(by clear * - hM3 hcfl; omega)).deg ≤ it.deg := fun it hit => by
    rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
    by_cases he : i = M - 1; subst he; exact le_rfl
    exact list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM3 hcfl; omega)
  let xb := (bf[M - 1]'(by clear * - hM3 hbfl; omega)).deg
  let yc := (cf[M - 1]'(by clear * - hM3 hcfl; omega)).deg
  have hxb2 : 2 ≤ xb := hb2 _ (List.getElem_mem _)
  have hyc2 : 2 ≤ yc := hc2 _ (List.getElem_mem _)
  have hxb_sum : M * (xb - 2) ≤ 1 + sr + c₁ := by
    have h1 := list_length_mul_le_sum (L := bf.map (fun it => it.deg - 2)) (a := xb - 2)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; have := hb_lb it hit; clear * - this; omega)
    have h2 := list_sum_sub2_items bf hb2
    simp [hbfl] at h1; clear * - h1 h2 hs1 hbfl; omega
  have hyc_sum : M * (yc - 2) ≤ 1 + sr + b₁ := by
    have h1 := list_length_mul_le_sum (L := cf.map (fun it => it.deg - 2)) (a := yc - 2)
      (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; have := hc_lb it hit; clear * - this; omega)
    have h2 := list_sum_sub2_items cf hc2
    simp [hcfl] at h1; clear * - h1 h2 hs1 hs2 hcfl; omega
  have hsum_dF : ∀ (L : List S5Item) (hL : L.length = M) (i : Fin (M - 1)),
      (L[0]'(s5_lt0_len hL hM3)).dF + (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF ≤ s5ItemsDF L := fun L hL i => by
    cases L with | nil => simp at hL; omega | cons a tl =>
      simp only [s5ItemsDF, List.map_cons, List.sum_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) (List.getElem_mem (l := tl) (n := i.val) (by simp at hL; clear * - hL i; omega))); omega
  have hsum_dF3 : ∀ (L : List S5Item) (hL : L.length = M) (i j k : Fin M), i ≠ j → i ≠ k → j ≠ k →
      (L[i.val]'(by clear * - i hL; omega)).dF + (L[j.val]'(by clear * - j hL; omega)).dF +
      (L[k.val]'(by clear * - k hL; omega)).dF ≤ s5ItemsDF L := fun L hL i j k hij hik hjk => by
    have h1 : (L.map S5Item.dF).sum = ∑ r : Fin M, (L[r.val]'(by clear * - r hL; omega)).dF := by
      rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro r hr _; simp
    dsimp only [s5ItemsDF]; rw [h1]
    have hle := Finset.sum_le_sum_of_subset (f := fun r : Fin M => (L[r.val]'(by clear * - r hL; omega)).dF)
      (Finset.subset_univ ({i, j, k} : Finset (Fin M)))
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at hle; omega
  have h2D_b2 : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 2 →
      2 * (bf[i]'(by clear * - hi hbfl; omega)).dF ≤ s5ItemsDF bf + 1 := fun i hi hd2 => by
    rcases hbf_d2 _ (List.getElem_mem _) hd2 with h0 | ⟨w, hw_er, hzw⟩
    · omega
    · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := bf) (n := i) (by clear * - hi hbfl; omega)))
      have hsum := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
      rw [Multiset.coe_erase, Multiset.map_coe, Multiset.sum_coe] at hsum
      have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
      dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega
  have hsr_c : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
      (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (bf[1]'(s5_lt1_len hbfl hM3)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg ∧
        (bf[2]'(by clear * - hM3 hbfl; omega)).deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg) :=
    ⟨hsr, fun h3 => ⟨by clear * - hsrb h3; omega, by clear * - hsrc h3; omega, hb_dom _ (List.getElem_mem _), hb_dom _ (List.getElem_mem _)⟩⟩
  have hsr_both : sr ≤ s5DcapAll bf cf ∨
      (M = 3 ∧ sr ≤ b₁ ∧ sr ≤ c₁ ∧ (∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg) ∧
        (∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)) := by
    rcases hsr with h | h; exact Or.inl h; exact Or.inr ⟨h, by clear * - hsrb h; omega, by clear * - hsrc h; omega, hb_dom, hc_dom⟩
  have hS_ge3_ne : (Finset.univ.filter (fun i : Fin M => 3 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg)).Nonempty :=
    ⟨⟨0, by clear * - hM3; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcf0⟩⟩
  rcases Finset.exists_max_image _ (fun i : Fin M => (cf[i.val]'(by clear * - i hcfl; omega)).dF) hS_ge3_ne with
    ⟨ic, hic_mem, hic_max⟩
  have hic_ge3 : 3 ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).deg := (Finset.mem_filter.mp hic_mem).2
  have hic_max' : ∀ j : Fin M, 3 ≤ (cf[j.val]'(by clear * - j hcfl; omega)).deg →
      (cf[j.val]'(by clear * - j hcfl; omega)).dF ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF :=
    fun j hj => hic_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hic_dom_all : ∀ j : Fin M, (cf[j.val]'(by clear * - j hcfl; omega)).dF ≤
      (cf[ic.val]'(by clear * - ic hcfl; omega)).dF + Dm ∨
      ((cf[j.val]'(by clear * - j hcfl; omega)).deg = 2 ∧
        s5ItemO (cf[j.val]'(by clear * - j hcfl; omega)) = 0 ∧
        2 * (cf[j.val]'(by clear * - j hcfl; omega)).dF + Dm ≤ s5ItemsDF cf + 1) := fun j => by
    rcases hcf_dom_ex _ (List.getElem_mem (n := j.val) (by clear * - j hcfl; omega)) with ⟨w, hw_in, hw3, hle⟩ | h2
    · left; rcases List.getElem_of_mem hw_in with ⟨k, hk, rfl⟩
      have h1 := hic_max' ⟨k, by clear * - hk hcfl; omega⟩ hw3; dsimp only at h1; clear * - hle h1; omega
    · exact Or.inr h2
  have hc_sp : ∀ it ∈ cf, it.dF = it.u1 + s5ItemO it :=
    fun it hit => s5Item_dF_eq_u1_add_O it (fun op hop => (hcf_ops it hit op hop).1)
  have hO_from_max : ∀ (z : S5Item) (hz : z ∈ cf) (B0_v : ℕ),
      (∀ w ∈ cf, 0 < s5ItemO w → 3 ≤ w.deg ∧ Dm - 2 ≤ B0_v + w.u1) →
      Dm - 2 ≤ B0_v + z.u1 → (∀ w ∈ cf, 3 ≤ w.deg → w.dF ≤ z.dF) →
      ∀ w ∈ cf, s5ItemO w ≤ s5ItemO z + (max (Dm - 2) (B0_v + z.u1) - (Dm - 2)) + Dm := fun z hz B0_v hOu1 hzu1 hzmax w hw => by
    by_cases hO0 : s5ItemO w = 0
    · rw [hO0]; omega
    · have hwp := hOu1 w hw (by clear * - hO0; omega)
      have hle := hzmax w hw hwp.1
      have hspw := hc_sp w hw; have hspz := hc_sp z hz
      clear * - hwp hle hspw hspz hzu1; omega
  have hic_info : 0 < ic.val ∧ Dm + 1 ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF ∧
      (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[ic.val]'(by clear * - ic hcfl; omega)).u1) ∧
      ((cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm < (cf[ic.val]'(by clear * - ic hcfl; omega)).dF ∨
        (¬ (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF) ∧ (cf[0]'(s5_lt0_len hcfl hM3)).dF < (cf[ic.val]'(by clear * - ic hcfl; omega)).dF)) := by
    by_cases hco : ∀ u : Fin (M - 1), (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF ≤
        (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm ∨
        ((cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).deg = 2 ∧
          s5ItemO (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)) = 0 ∧
          2 * (cf[u.val + 1]'(s5_lt_succ_len hcfl u.isLt)).dF + Dm ≤ s5ItemsDF cf + 1)
    · have hnot_hub : ¬ (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨
          ((∀ w ∈ cf, 3 ≤ w.deg → w.dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF) ∧
            Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).u1)) := fun h => hbr1 ⟨h, hco⟩
      have hnb0 : ¬ (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF) := fun h => hnot_hub (Or.inl h)
      rcases hDm_hub with h | ⟨⟨yO, hyO_in, hyO_dm⟩, hOu1⟩
      · exact (hnb0 h).elim
      · have hyO_p := hOu1 yO hyO_in (by clear * - hyO_dm hDm3; omega)
        have hyO_df : Dm + 1 ≤ yO.dF := by have := hc_sp yO hyO_in; clear * - this hyO_dm hyO_p hnb0 hDm3; omega
        rcases List.getElem_of_mem hyO_in with ⟨ky, hky, rfl⟩
        have hCic_lb : Dm + 1 ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF := by
          have := hic_max' ⟨ky, by clear * - hky hcfl; omega⟩ hyO_p.1; dsimp only at this; clear * - this hyO_df; omega
        have hic_u1 : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[ic.val]'(by clear * - ic hcfl; omega)).u1 := by
          by_cases hOz : s5ItemO (cf[ic.val]'(by clear * - ic hcfl; omega)) = 0
          · have := hc_sp _ (List.getElem_mem (l := cf) (n := ic.val) (by clear * - ic hcfl; omega)); clear * - this hOz hCic_lb hDm3; omega
          · exact (hOu1 _ (List.getElem_mem (l := cf) (n := ic.val) (by clear * - ic hcfl; omega)) (by clear * - hOz; omega)).2
        have hlt0 : (cf[0]'(s5_lt0_len hcfl hM3)).dF < (cf[ic.val]'(by clear * - ic hcfl; omega)).dF := by
          by_contra hle
          have heq0 : (cf[0]'(s5_lt0_len hcfl hM3)).dF = (cf[ic.val]'(by clear * - ic hcfl; omega)).dF := by
            have := hic_max' ⟨0, by clear * - hM3; omega⟩ hcf0; dsimp only at this; clear * - this hle; omega
          have hc0_u1 : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[0]'(s5_lt0_len hcfl hM3)).u1 := by
            by_cases hOz : s5ItemO (cf[0]'(s5_lt0_len hcfl hM3)) = 0
            · have := hc_sp _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega)); clear * - this hOz heq0 hCic_lb hDm3; omega
            · exact (hOu1 _ (List.getElem_mem (l := cf) (n := 0) (by clear * - hM3 hcfl; omega)) (by clear * - hOz; omega)).2
          exact hnot_hub (Or.inr ⟨fun w hw hw3 => by
            rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩
            have := hic_max' ⟨j, by clear * - hj hcfl; omega⟩ hw3; dsimp only at this; clear * - this heq0; omega, hc0_u1⟩)
        have hic_pos : 0 < ic.val := by
          by_contra hz; have h0 : ic.val = 0 := by clear * - hz; omega
          simp only [h0] at hlt0; omega
        exact ⟨hic_pos, hCic_lb, hic_u1, Or.inr ⟨hnb0, hlt0⟩⟩
    · push Not at hco; rcases hco with ⟨u_viol, hu_viol, hu_not_u1⟩
      have hic_gt : (cf[0]'(s5_lt0_len hcfl hM3)).dF + Dm < (cf[ic.val]'(by clear * - ic hcfl; omega)).dF := by
        by_cases huv3 : 3 ≤ (cf[u_viol.val + 1]'(s5_lt_succ_len hcfl u_viol.isLt)).deg
        · have h1 := hic_max' ⟨u_viol.val + 1, by clear * - u_viol; omega⟩ huv3; dsimp only at h1; clear * - h1 hu_viol; omega
        · have huv2 : (cf[u_viol.val + 1]'(s5_lt_succ_len hcfl u_viol.isLt)).deg = 2 := by
            have := hc2 _ (List.getElem_mem (l := cf) (n := u_viol.val + 1) (by clear * - u_viol hcfl; omega)); clear * - this huv3; omega
          rcases hcf_d2_top _ (List.getElem_mem (l := cf) (n := u_viol.val + 1) (by clear * - u_viol hcfl; omega)) huv2 with htop | ⟨w, hw_in, hw3, hzw⟩ | ⟨hO0, h2u1⟩
          · exfalso; clear * - htop hu_viol; omega
          · rcases List.getElem_of_mem hw_in with ⟨kw, hkw, rfl⟩
            have h1 := hic_max' ⟨kw, by clear * - hkw hcfl; omega⟩ hw3; dsimp only at h1; clear * - h1 hzw hu_viol; omega
          · exfalso; have := hu_not_u1 huv2 hO0; clear * - this h2u1; omega
      have hic_pos : 0 < ic.val := by
        by_contra hz; have h0 : ic.val = 0 := by clear * - hz; omega
        simp only [h0] at hic_gt; clear * - hic_gt hDm3; omega
      have hCic_lb : Dm + 1 ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF := by clear * - hic_gt; omega
      have hic_hub : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + (cf[ic.val]'(by clear * - ic hcfl; omega)).u1 := by
        rcases hDm_hub with h | ⟨_, hOu1⟩
        · clear * - h; omega
        · by_cases hOz : s5ItemO (cf[ic.val]'(by clear * - ic hcfl; omega)) = 0
          · have := hc_sp _ (List.getElem_mem (l := cf) (n := ic.val) (by clear * - ic hcfl; omega)); clear * - this hOz hCic_lb hDm3; omega
          · exact (hOu1 _ (List.getElem_mem (l := cf) (n := ic.val) (by clear * - ic hcfl; omega)) (by clear * - hOz; omega)).2
      exact ⟨hic_pos, hCic_lb, hic_hub, Or.inl hic_gt⟩
  rcases hic_info with ⟨hic_pos, hCic_lb, hic_hub, hic_gap_cond⟩
  have hic_gap : (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).deg + xb :=
    hcf_gap _ (List.getElem_mem _) hic_ge3 hic_gap_cond
  let uc : Fin (M - 1) := ⟨ic.val - 1, by clear * - ic hic_pos; omega⟩
  have huc_eq : uc.val + 1 = ic.val := by dsimp only [uc]; clear * - hic_pos; omega
  rcases s5_hub_swap_c_xor bf cf hM3 hbfl hcfl hb2 hbf0 hc2 hcf0 hs1 hs2 hsr_c uc
      (by simpa [huc_eq] using hic_ge3) with
    ⟨d00_1, ds_1, de_1, js_1, je_1, di_1, ebi_1, eci_1, eb0_1, ec0_1, hdil_1, hebl_1, hecl_1,
     hcsw1l, hcsw1ms, hcsw1_0, hcsw1_k, hcsw1_o, hdt_1, hb0e_1, hc0e_1, hpt_1, hebt_1, hect_1, hne_1, hxor_1⟩
  set c_sw1 := cf.swap 0 (uc.val + 1)
  change ∀ i (hi : i < M - 1),
      2 + di_1[i]'(hdil_1.symm ▸ hi) + (if i = je_1.val then de_1 else 0) + ebi_1[i]'(hebl_1.symm ▸ hi) =
        (bf[i + 1]'(s5_succ_lt hbfl hi)).deg ∧
      2 + di_1[i]'(hdil_1.symm ▸ hi) + (if i = js_1.val then ds_1 else 0) + eci_1[i]'(hecl_1.symm ▸ hi) =
        (c_sw1[i + 1]'(s5_succ_lt hcsw1l hi)).deg at hpt_1
  have hms1_c : s5ItemsCMs c_sw1 = s5ItemsCMs cf := by simpa [s5ItemsCMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbc)) hcsw1ms
  have hms1_be : s5ItemsBExt c_sw1 = s5ItemsBExt cf := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcsw1ms
  have hms1_ce : s5ItemsCExt c_sw1 = s5ItemsCExt cf := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcsw1ms
  have hms1_df : s5ItemsDF c_sw1 = s5ItemsDF cf := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcsw1ms
  have hms1_ds : s5ItemsDS c_sw1 = s5ItemsDS cf := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcsw1ms
  have hms1_u1 : s5ItemsU1 c_sw1 = s5ItemsU1 cf := by simpa [s5ItemsU1] using congrArg (fun m : Multiset S5Item => (m.map S5Item.u1).sum) hcsw1ms
  have hcsw1_sub : ∀ it ∈ c_sw1, it ∈ cf := fun it hit => Multiset.mem_coe.mp (hcsw1ms ▸ Multiset.mem_coe.mpr hit)
  have hcsw1_0_eq : c_sw1[0]'(by clear * - hM3 hcsw1l; omega) = cf[ic.val]'(by clear * - ic hcfl; omega) := by
    rw [hcsw1_0]; congr 1
  have hO_sw1 : ∀ v : Fin (M - 1), ((c_sw1[v.val + 1]'(by clear * - v hcsw1l; omega)).dF ≤
      (c_sw1[0]'(by clear * - hM3 hcsw1l; omega)).dF + Dm ∨
      ((c_sw1[v.val + 1]'(by clear * - v hcsw1l; omega)).deg = 2 ∧
        s5ItemO (c_sw1[v.val + 1]'(by clear * - v hcsw1l; omega)) = 0 ∧
        2 * (c_sw1[v.val + 1]'(by clear * - v hcsw1l; omega)).dF + Dm ≤ s5ItemsDF c_sw1 + 1)) ∧
      (Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF ∨ s5ItemO (c_sw1[v.val + 1]'(by clear * - v hcsw1l; omega)) ≤
        s5ItemO (c_sw1[0]'(by clear * - hM3 hcsw1l; omega)) +
        (max (Dm - 2) ((bf[0]'(s5_lt0_len hbfl hM3)).dF + (c_sw1[0]'(by clear * - hM3 hcsw1l; omega)).u1) - (Dm - 2)) + Dm) := fun v => by
    refine ⟨by
        rw [hcsw1_0_eq, hms1_df]; rcases List.getElem_of_mem (hcsw1_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcsw1l; omega))) with ⟨k, hk, hk_eq⟩
        rw [← hk_eq]; exact hic_dom_all ⟨k, by clear * - hk hcfl; omega⟩, ?_⟩
    rcases hDm_hub with h | ⟨_, hOu1⟩
    · exact Or.inl h
    · right; rw [hcsw1_0_eq]
      exact hO_from_max _ (List.getElem_mem _) _ hOu1 hic_hub
        (fun w hw hw3 => by rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩; exact hic_max' ⟨j, by clear * - hj hcfl; omega⟩ hw3)
        _ (hcsw1_sub _ (List.getElem_mem _))
  have hC3_sw1 : ∀ v : Fin (M - 1), 3 ≤ (c_sw1[v.val + 1]'(by clear * - v hcsw1l; omega)).deg →
      (c_sw1[v.val + 1]'(by clear * - v hcsw1l; omega)).dF ≤ (c_sw1[0]'(by clear * - hM3 hcsw1l; omega)).dF := fun v hv3 => by
    rw [hcsw1_0_eq]; rcases List.getElem_of_mem (hcsw1_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcsw1l; omega))) with ⟨k, hk, hk_eq⟩
    rw [← hk_eq] at hv3 ⊢; exact hic_max' ⟨k, by clear * - hk hcfl; omega⟩ hv3
  by_cases hid1_ok : ∀ v : Fin (M - 1),
      1 + ((bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)).dF + (c_sw1[v.val + 1]'(by clear * - v hcsw1l; omega)).dF) +
        (ebi_1[v.val]'(by clear * - v hebl_1; omega) + eci_1[v.val]'(by clear * - v hecl_1; omega)) ≤ (t - M) + q - 1
  · have hna3_1 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ c_sw1, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
      rintro ⟨h1, h2, h3, h4, h5⟩; exact hna3 ⟨h1, fun it hit => h2 it (Multiset.mem_coe.mp (hcsw1ms.symm ▸ Multiset.mem_coe.mpr hit)), h3, h4, h5⟩
    rw [← hcsw1ms]
    exact s5_F3A_dmge3_close_alloc (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf c_sw1 hbfl hcsw1l
        hbf_all (fun it hit => hcf_all it (hcsw1_sub it hit)) hbf_op1 (fun it hit => hcf_ops it (hcsw1_sub it hit))
        hbf_d2
        (by have h1 := hCap0.1
            have h2 := hCap0.2 _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega)) _
              (hcsw1_sub _ (List.getElem_mem (l := c_sw1) (n := 0) (by clear * - hM3 hcsw1l; omega)))
            rw [hms1_u1]; clear * - h1 h2 hDm3; omega)
        (by rw [hms1_df]; exact hCap_df)
        (by rw [hms1_df]; exact hDm_ex) hO_sw1
        (Or.inl ⟨hC3_sw1, by rw [hcsw1_0_eq]; exact hCic_lb, fun ⟨z, hz_in, hz2⟩ it hit => by
          have hxb_eq2 : xb = 2 := by have := hb_lb z hz_in; clear * - this hz2 hxb2; omega
          have h1 := hc_dom it (hcsw1_sub it hit); rw [hcsw1_0_eq]; clear * - h1 hic_gap hxb_eq2; omega⟩)
        (Or.inl hb_dom) hub_b hna3_1 js_1 je_1 di_1 ebi_1 eci_1 hdil_1 hebl_1 hecl_1 (Or.inl (by rw [hcsw1_0_eq]; exact hic_hub)) hdt_1 hb0e_1 hc0e_1 hpt_1
        hebt_1 hect_1 hne_1 hxor_1 (by rw [hms1_df]; exact hsum_f) hid1_ok (by rw [hms1_ds]; exact hd)
  · push Not at hid1_ok; rcases hid1_ok with ⟨uf, huf_gt⟩
    have hptf := hpt_1 uf.val uf.isLt
    have hbf_sum_uf : (bf[0]'(s5_lt0_len hbfl hM3)).dF + (bf[uf.val + 1]'(s5_lt_succ_len hbfl uf.isLt)).dF ≤ s5ItemsDF bf :=
      hsum_dF bf hbfl uf
    have hcf_sum_uf : (cf[ic.val]'(by clear * - ic hcfl; omega)).dF + (c_sw1[uf.val + 1]'(by clear * - uf hcsw1l; omega)).dF ≤ s5ItemsDF cf := by
      rw [← hms1_df, ← hcsw1_0_eq]; exact hsum_dF c_sw1 hcsw1l uf
    have hebf_le := List.le_sum_of_mem (List.getElem_mem (l := ebi_1) (n := uf.val) (by clear * - uf hebl_1; omega))
    have hecf_le := List.le_sum_of_mem (List.getElem_mem (l := eci_1) (n := uf.val) (by clear * - uf hecl_1; omega))
    have hbf_deg_le := hb_dom _ (List.getElem_mem (n := uf.val + 1) (by clear * - uf hbfl; omega))
    have hcf_deg_le := hc_dom _ (hcsw1_sub _ (List.getElem_mem (n := uf.val + 1) (by clear * - uf hcsw1l; omega)))
    have hbf_ge3 : 3 ≤ (bf[uf.val + 1]'(s5_lt_succ_len hbfl uf.isLt)).deg := by
      by_contra hlt
      have hbf2 : (bf[uf.val + 1]'(s5_lt_succ_len hbfl uf.isLt)).deg = 2 := by
        have := hb2 _ (List.getElem_mem (l := bf) (n := uf.val + 1) (by clear * - uf hbfl; omega)); clear * - this hlt; omega
      have hxb_eq2 : xb = 2 := by have := hb_lb _ (List.getElem_mem (n := uf.val + 1) (by clear * - uf hbfl; omega)); clear * - this hbf2 hxb2; omega
      have hebf0 : ebi_1[uf.val]'(by clear * - uf hebl_1; omega) = 0 := by clear * - hptf hbf2; omega
      have h2B := h2D_b2 (uf.val + 1) (by clear * - uf; omega) hbf2
      have hcase : ((c_sw1[uf.val + 1]'(by clear * - uf hcsw1l; omega)).dF ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF ∧
            eci_1[uf.val]'(by clear * - uf hecl_1; omega) ≤ b₁ ∧ 2 * eci_1[uf.val]'(by clear * - uf hecl_1; omega) ≤ 3 + sr + b₁ ∧ sr + 3 ≤ M + c₁) ∨
          (eci_1[uf.val]'(by clear * - uf hecl_1; omega) = 0 ∧
            ((c_sw1[uf.val + 1]'(by clear * - uf hcsw1l; omega)).dF ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF + Dm ∨
              2 * (c_sw1[uf.val + 1]'(by clear * - uf hcsw1l; omega)).dF + Dm ≤ s5ItemsDF cf + 1)) := by
        by_cases hcf2 : (c_sw1[uf.val + 1]'(by clear * - uf hcsw1l; omega)).deg = 2
        · right; exact ⟨by clear * - hptf hcf2; omega, by rw [← hcsw1_0_eq, ← hms1_df]; exact (hO_sw1 uf).1.imp id (fun h => h.2.2)⟩
        · left
          have hcf3 : 3 ≤ (c_sw1[uf.val + 1]'(by clear * - uf hcsw1l; omega)).deg := by
            have := hc2 _ (hcsw1_sub _ (List.getElem_mem (n := uf.val + 1) (by clear * - uf hcsw1l; omega))); clear * - this hcf2; omega
          refine ⟨by rw [← hcsw1_0_eq]; exact hC3_sw1 uf hcf3, by clear * - hecf_le hect_1; omega, ?_, hsrc⟩
          rw [hcsw1_0_eq] at hc0e_1; clear * - hptf hcf_deg_le hic_gap hxb_eq2 hc0e_1 hdt_1 hecf_le hect_1; omega
      have hle := s5_dmge3_deg2_cost_le hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f
        hCap_df h2B (by clear * - hbf_sum_uf; omega) hCic_lb hcf_sum_uf hcase
      clear * - hle huf_gt hebf0; omega
    have hCu_case : (c_sw1[uf.val + 1]'(by clear * - uf hcsw1l; omega)).dF ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF ∨
        (eci_1[uf.val]'(by clear * - uf hecl_1; omega) = 0 ∧
          ((c_sw1[uf.val + 1]'(by clear * - uf hcsw1l; omega)).dF ≤ (cf[ic.val]'(by clear * - ic hcfl; omega)).dF + Dm ∨
            2 * (c_sw1[uf.val + 1]'(by clear * - uf hcsw1l; omega)).dF + Dm ≤ s5ItemsDF cf + 1)) := by
      by_cases hcf2 : (c_sw1[uf.val + 1]'(by clear * - uf hcsw1l; omega)).deg = 2
      · exact Or.inr ⟨by clear * - hptf hcf2; omega, by rw [← hcsw1_0_eq, ← hms1_df]; exact (hO_sw1 uf).1.imp id (fun h => h.2.2)⟩
      · have hcf3 : 3 ≤ (c_sw1[uf.val + 1]'(by clear * - uf hcsw1l; omega)).deg := by
          have := hc2 _ (hcsw1_sub _ (List.getElem_mem (n := uf.val + 1) (by clear * - uf hcsw1l; omega))); clear * - this hcf2; omega
        exact Or.inl (by rw [← hcsw1_0_eq]; exact hC3_sw1 uf hcf3)
    have hW_case :
        (ebi_1[uf.val]'(by clear * - uf hebl_1; omega) = 0 ∧ eci_1[uf.val]'(by clear * - uf hecl_1; omega) ≤ b₁ ∧
          2 * eci_1[uf.val]'(by clear * - uf hecl_1; omega) ≤ 1 + sr + b₁ + xb) ∨
        (eci_1[uf.val]'(by clear * - uf hecl_1; omega) = 0 ∧ ebi_1[uf.val]'(by clear * - uf hebl_1; omega) ≤ c₁ ∧
          2 * ebi_1[uf.val]'(by clear * - uf hebl_1; omega) ≤ 1 + sr + c₁) ∨
        (ebi_1[uf.val]'(by clear * - uf hebl_1; omega) + (xb - 3) ≤ c₁ ∧ 2 * ebi_1[uf.val]'(by clear * - uf hebl_1; omega) ≤ c₁ + 1 ∧
          eci_1[uf.val]'(by clear * - uf hecl_1; omega) ≤ b₁ ∧ 2 * eci_1[uf.val]'(by clear * - uf hecl_1; omega) ≤ b₁ + xb + 1) := by
      rw [hcsw1_0_eq] at hc0e_1
      have hxb_b0 : xb ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg :=
        hb_lb _ (List.getElem_mem (l := bf) (n := 0) (by clear * - hM3 hbfl; omega))
      by_cases hdp : 0 < d00_1 + ds_1 + de_1
      · rcases hxor_1 hdp uf.val uf.isLt with hz | hz
        · left; exact ⟨hz, by clear * - hecf_le hect_1; omega, by clear * - hptf hcf_deg_le hic_gap hc0e_1 hdt_1 hecf_le hect_1; omega⟩
        · right; left; exact ⟨hz, by clear * - hebf_le hebt_1; omega, by clear * - hptf hbf_deg_le hb0e_1 hdt_1 hebf_le hebt_1; omega⟩
      · right; right
        have hds0 : ds_1 = 0 := by clear * - hdp; omega
        have hde0 : de_1 = 0 := by clear * - hdp; omega
        simp only [hds0, hde0, ite_self, add_zero] at hptf
        exact ⟨by clear * - hdp hebf_le hebt_1 hb0e_1 hxb_b0; omega, by clear * - hdp hptf hbf_deg_le hb0e_1 hebf_le hebt_1; omega,
          by clear * - hecf_le hect_1; omega, by clear * - hdp hptf hcf_deg_le hic_gap hc0e_1 hecf_le hect_1; omega⟩
    have hBuf_gt : (bf[0]'(s5_lt0_len hbfl hM3)).dF < (bf[uf.val + 1]'(s5_lt_succ_len hbfl uf.isLt)).dF :=
      s5_dmge3_branch2_bu_gt_b0 hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 hsum_f hsrc hsrb hxb2 hxb_sum
        hCap_df hbf_sum_uf hub_b hCic_lb hcf_sum_uf hCu_case hW_case huf_gt
    let Sb : Finset (Fin (M - 1)) := Finset.univ.filter (fun w : Fin (M - 1) => 3 ≤ (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).deg)
    have hSb_ne : Sb.Nonempty := ⟨uf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbf_ge3⟩⟩
    rcases Finset.exists_max_image Sb (fun w : Fin (M - 1) => (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).dF) hSb_ne with
      ⟨ub, hub_mem, hub_max⟩
    have hub_ge3 : 3 ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).deg := (Finset.mem_filter.mp hub_mem).2
    have hub_max' : ∀ w : Fin (M - 1), 3 ≤ (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).deg →
        (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).dF ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF :=
      fun w hw => hub_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
    have hub_gt : (bf[0]'(s5_lt0_len hbfl hM3)).dF < (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF :=
      lt_of_lt_of_le hBuf_gt (hub_max' uf hbf_ge3)
    have hub_gap : (bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).deg + yc :=
      hbf_gap _ (List.getElem_mem _) hub_ge3 hub_gt
    rcases s5_hub_swap_bc_both bf cf hM3 hbfl hcfl hb2 hbf0 hc2 hcf0 hs1 hs2 hsr_both ub uc hub_ge3
        (by simpa [huc_eq] using hic_ge3) with
      ⟨b_sw, c_sw, d00', ds', de', js', je', di0', ebi0', eci0', eb0', ec0', hbswl, hcswl, hdil0', hebl0', hecl0',
       hbswms, hcswms, hbsw0, hcsw0, hbsw_ub, hcsw_ub, hsw_uc, hsw_oth, hdt0', hb0e', hc0e', hpt0', hebt0', hect0', hne', hxor0'⟩
    rcases s5_rebalance_alloc hM3 b_sw c_sw hbswl hcswl js' je' di0' ebi0' eci0' hdil0' hebl0' hecl0' hdt0' hpt0' hebt0' hect0' hxor0' with
      ⟨di', ebi', eci', hdil', hebl', hecl', hdt', hpt', hebt', hect', hxor', hbal'⟩
    have hms_w : s5ItemsWMs b_sw = s5ItemsWMs bf := by simpa [s5ItemsWMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbswms
    have hms_c : s5ItemsCMs c_sw = s5ItemsCMs cf := by simpa [s5ItemsCMs] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbc)) hcswms
    have hms_be_b : s5ItemsBExt b_sw = s5ItemsBExt bf := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbswms
    have hms_ce_b : s5ItemsCExt b_sw = s5ItemsCExt bf := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbswms
    have hms_be_c : s5ItemsBExt c_sw = s5ItemsBExt cf := by simpa [s5ItemsBExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcswms
    have hms_ce_c : s5ItemsCExt c_sw = s5ItemsCExt cf := by simpa [s5ItemsCExt] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcswms
    have hms_df_b : s5ItemsDF b_sw = s5ItemsDF bf := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbswms
    have hms_df_c : s5ItemsDF c_sw = s5ItemsDF cf := by simpa [s5ItemsDF] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcswms
    have hms_ds_b : s5ItemsDS b_sw = s5ItemsDS bf := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbswms
    have hms_ds_c : s5ItemsDS c_sw = s5ItemsDS cf := by simpa [s5ItemsDS] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcswms
    have hms_u1_c : s5ItemsU1 c_sw = s5ItemsU1 cf := by simpa [s5ItemsU1] using congrArg (fun m : Multiset S5Item => (m.map S5Item.u1).sum) hcswms
    have hbsw_sub : ∀ it ∈ b_sw, it ∈ bf := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
    have hcsw_sub : ∀ it ∈ c_sw, it ∈ cf := fun it hit => Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)
    have hcsw0_eq : c_sw[0]'(s5_lt0_len hcswl hM3) = cf[ic.val]'(by clear * - ic hcfl; omega) := by
      rw [hcsw0]; congr 1
    have hcost_bc := s5_F3A_dmge3_br2_cost_bc hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 bf cf hbfl hcfl hb2 hc2
      hb_dom hc_dom hb_lb hc_lb hxb2 hyc2 hxb_sum hyc_sum hsum_f hCap_df hsrc hsrb hub_b h2D_b2 hcf0
      ic hic_max' hCic_lb hic_dom_all hic_gap ub uc hub_gt hub_max' hub_gap b_sw c_sw hbswl hcswl
      hbsw_sub hcsw_sub hms_df_c hbsw0 hcsw0_eq hbsw_ub hcsw_ub hsw_uc hsw_oth js' je' di' ebi' eci'
      hdil' hebl' hecl' hdt' hb0e' hc0e' hpt' hebt' hect' hxor' hbal'
    have hO_bc : ∀ v : Fin (M - 1), ((c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤
        (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + Dm ∨
        ((c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg = 2 ∧
          s5ItemO (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)) = 0 ∧
          2 * (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF + Dm ≤ s5ItemsDF c_sw + 1)) ∧
        (Dm - 2 ≤ (b_sw[0]'(s5_lt0_len hbswl hM3)).dF ∨ s5ItemO (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)) ≤
          s5ItemO (c_sw[0]'(s5_lt0_len hcswl hM3)) +
          (max (Dm - 2) ((b_sw[0]'(s5_lt0_len hbswl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1) - (Dm - 2)) + Dm) := fun v => by
      refine ⟨by
          rw [hcsw0_eq, hms_df_c]; rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨k, hk, hk_eq⟩
          rw [← hk_eq]; exact hic_dom_all ⟨k, by clear * - hk hcfl; omega⟩, ?_⟩
      rcases hDm_hub with h | ⟨_, hOu1⟩
      · exact Or.inl (by rw [hbsw0]; clear * - h hub_gt; omega)
      · right; rw [hcsw0_eq]
        exact hO_from_max _ (List.getElem_mem _) _
          (fun w hw hO => ⟨(hOu1 w hw hO).1, by have := (hOu1 w hw hO).2; rw [hbsw0]; clear * - this hub_gt; omega⟩)
          (by rw [hbsw0]; clear * - hic_hub hub_gt; omega)
          (fun w hw hw3 => by rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩; exact hic_max' ⟨j, by clear * - hj hcfl; omega⟩ hw3)
          _ (hcsw_sub _ (List.getElem_mem _))
    have hna3_bc : ¬ ((∀ it ∈ b_sw, it.deg = 3) ∧ (∀ it ∈ c_sw, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
      rintro ⟨h1, h2, h3, h4, h5⟩
      exact hna3 ⟨fun it hit => h1 it (Multiset.mem_coe.mp (hbswms.symm ▸ Multiset.mem_coe.mpr hit)),
        fun it hit => h2 it (Multiset.mem_coe.mp (hcswms.symm ▸ Multiset.mem_coe.mpr hit)), h3, h4, h5⟩
    rw [← hbswms, ← hcswms]
    exact s5_F3A_dmge3_close_alloc (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 b_sw c_sw hbswl hcswl
        (fun it hit => hbf_all it (hbsw_sub it hit)) (fun it hit => hcf_all it (hcsw_sub it hit))
        (fun it hit => hbf_op1 it (hbsw_sub it hit)) (fun it hit => hcf_ops it (hcsw_sub it hit))
        (fun z hz hz2 => by
          rcases hbf_d2 z (hbsw_sub z hz) hz2 with h0 | ⟨w, hw_er, hzw⟩
          · exact Or.inl h0
          · exact Or.inr ⟨w, Multiset.mem_coe.mp (by rw [← Multiset.coe_erase, hbswms, Multiset.coe_erase]; exact Multiset.mem_coe.mpr hw_er), hzw⟩)
        (by have h1 := hCap0.1
            have h2 := hCap0.2 _ (hbsw_sub _ (List.getElem_mem (l := b_sw) (n := 0) (by clear * - hM3 hbswl; omega))) _
              (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := 0) (by clear * - hM3 hcswl; omega)))
            rw [hms_df_b, hms_u1_c]; clear * - h1 h2 hDm3; omega)
        (by rw [hms_df_b, hms_df_c]; exact hCap_df)
        (by rw [hms_df_c]; exact hDm_ex) hO_bc
        (Or.inl ⟨fun v hv3 => by
          rw [hcsw0_eq]; rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨k, hk, hk_eq⟩
          rw [← hk_eq] at hv3 ⊢; exact hic_max' ⟨k, by clear * - hk hcfl; omega⟩ hv3,
          by rw [hcsw0_eq]; exact hCic_lb, fun ⟨z, hz_in, hz2⟩ it hit => by
            have hxb_eq2 : xb = 2 := by have := hb_lb z (hbsw_sub z hz_in); clear * - this hz2 hxb2; omega
            have h1 := hc_dom it (hcsw_sub it hit); rw [hcsw0_eq]; clear * - h1 hic_gap hxb_eq2; omega⟩)
        (Or.inr (Or.inl ⟨by rw [hbsw0, hcsw0_eq]; clear * - hic_hub hub_gt hDm3; omega, by
          rcases hDm_hub with h | ⟨_, hOu1⟩
          · exact Or.inl (by rw [hbsw0]; clear * - h hub_gt hDm3; omega)
          · right; intro v
            have hle := hO_from_max _ (List.getElem_mem (n := ic.val) (by clear * - ic hcfl; omega)) _
              hOu1 hic_hub (fun w hw hw3 => by rcases List.getElem_of_mem hw with ⟨j, hj, rfl⟩; exact hic_max' ⟨j, by clear * - hj hcfl; omega⟩ hw3)
              _ (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega)))
            rw [hbsw0, hcsw0_eq]; clear * - hle hic_hub hub_gt hDm3; omega⟩))
        (by rw [hms_df_b]; exact hub_b) hna3_bc js' je' di' ebi' eci' hdil' hebl' hecl' (Or.inl (by rw [hbsw0, hcsw0_eq]; clear * - hic_hub hub_gt; omega)) hdt' hb0e' hc0e' hpt'
        hebt' hect' hne' hxor' (by rw [hms_df_b, hms_df_c]; exact hsum_f) hcost_bc
        (by rw [hms_ds_b, hms_ds_c]; exact hd)


private lemma s5_F3A_terminal_Dmge3_on_c {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(s5_lt0 hbfl hM3)).dF < it.dF → (bf[0]'(s5_lt0 hbfl hM3)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred hcfl hM3)).deg)
    (hcf_gap : ∀ it ∈ cf, 3 ≤ it.deg → ((cf[0]'(s5_lt0 hcfl hM3)).dF + Dm < it.dF ∨
      (¬ (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∧ (cf[0]'(s5_lt0 hcfl hM3)).dF < it.dF)) →
      (cf[0]'(s5_lt0 hcfl hM3)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred hbfl hM3)).deg)
    (hDm_hub : (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∨
      ((∃ y ∈ cf, Dm ≤ s5ItemO y) ∧ (∀ y ∈ cf, 0 < s5ItemO y → 3 ≤ y.deg ∧ Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF + y.u1)))
    (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (hcf_dom_ex : ∀ it ∈ cf, (∃ w ∈ cf, 3 ≤ w.deg ∧ it.dF ≤ w.dF + Dm) ∨
      (it.deg = 2 ∧ s5ItemO it = 0 ∧ 2 * it.dF + Dm ≤ s5ItemsDF cf + 1))
    (hcf_d2_top : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF + Dm ∨
      (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
      (s5ItemO z = 0 ∧ 2 * z.dF + Dm ≤ s5ItemsDF cf + 1))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
  swap
  · exact s5_originA_hi_regime_close hM3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl hbflex hcflex
      hbf_all hbf0 hcf_all hcf0 (fun h0 _ => by clear * - h0 hDm_ex hDm3; omega)
      hs1 hs2 hsum_f hsrc hsrb hsr hd
  rcases hlow with ⟨hMt1, hMpq⟩
  by_cases hbr1 : (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF ∨
      ((∀ w ∈ cf, 3 ≤ w.deg → w.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF) ∧
        Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF + (cf[0]'(s5_lt0 hcfl hM3)).u1)) ∧
      (∀ u : Fin (M - 1), (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF ≤
        (cf[0]'(s5_lt0 hcfl hM3)).dF + Dm ∨
        ((cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).deg = 2 ∧
          s5ItemO (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)) = 0 ∧
          2 * (cf[u.val + 1]'(s5_succ_lt hcfl u.isLt)).dF + Dm ≤ s5ItemsDF cf + 1))
  · exact s5_F3A_terminal_Dmge3_br1 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf cf hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2 hDm_hub hCap0 hCap_df hDm_ex
      hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hbr1 hd
  · exact s5_F3A_terminal_Dmge3_br2 hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 bf cf hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2 hbf_gap hcf_gap hDm_hub hCap0
      hCap_df hDm_ex hcf_dom_ex hcf_d2_top hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hbr1 hd


/-! ###### Part 5g.3c: Exact `b ↔ c` Involution (`s5OpFlip` / `s5ItemFlip`) for `F3-A` Symmetry -/


private lemma s5_F3A_terminal_Dmge3_bswap {d M p q t sr b₁ c₁ Dm : ℕ}
    (hM3 : 3 ≤ M) (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hb1 : 1 ≤ b₁) (hc1 : 1 ≤ c₁) (hDm3 : 3 ≤ Dm)
    (bf cf : List S5Item) (hbfl : bf.length = M) (hcfl : cf.length = M)
    (hbflex : List.Pairwise s5LexItems bf) (hcflex : List.Pairwise s5LexItems cf)
    (hbf_all : ∀ it ∈ bf, it.valid true) (hcf_all : ∀ it ∈ cf, it.valid false)
    (hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg)
    (hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg)
    (hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1)
    (hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm)
    (hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1)
    (hbf_gap : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(s5_lt0 hbfl hM3)).dF < it.dF →
      (bf[0]'(s5_lt0 hbfl hM3)).deg ≤ it.deg + (cf[M - 1]'(s5g_lt_pred hcfl hM3)).deg)
    (hcf_gap : ∀ it ∈ cf, 3 ≤ it.deg → ((cf[0]'(s5_lt0 hcfl hM3)).dF + Dm < it.dF ∨
      (¬ (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∧ (cf[0]'(s5_lt0 hcfl hM3)).dF < it.dF)) →
      (cf[0]'(s5_lt0 hcfl hM3)).deg ≤ it.deg + (bf[M - 1]'(s5g_lt_pred hbfl hM3)).deg)
    (hDm_ex_b : (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∨
      (∃ w ∈ bf, (3 ≤ w.deg ∧ Dm - 1 ≤ w.dF) ∨ (4 ≤ w.deg ∧ Dm - 2 ≤ w.dF) ∨
        (3 ≤ w.deg ∧ Dm - 2 ≤ w.dF ∧
          (3 ≤ (bf.filter (fun z => decide (1 ≤ z.dF))).length ∨
            (4 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg ∧
              ∀ it ∈ cf, it.deg = 3 → it.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF) ∨
            ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))) ∨
      (∃ B_hi C_hi : ℕ, Dm ≤ 2 + B_hi + C_hi ∧
        (∀ y ∈ cf, C_hi ≤ y.u1) ∧ (∀ y ∈ cf, 0 < s5ItemO y → 3 ≤ y.deg) ∧
        (∃ y ∈ cf, Dm ≤ s5ItemO y) ∧
        (B_hi ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF ∨
          ∃ w ∈ bf, 3 ≤ w.deg ∧ B_hi ≤ w.dF ∧
            (4 ≤ w.deg ∨ ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁)))))
    (hCap0 : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf)
    (hCap_df : 3 * Dm - 2 ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsDF cf)
    (hDm_ex : Dm ≤ s5ItemsDF cf)
    (hcf_dom_ex : ∀ it ∈ cf, (∃ w ∈ cf, 3 ≤ w.deg ∧ it.dF ≤ w.dF + Dm) ∨
      (it.deg = 2 ∧ s5ItemO it = 0 ∧ 2 * it.dF + Dm ≤ s5ItemsDF cf + 1))
    (hcf_d2_top : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF + Dm ∨
      (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
      (s5ItemO z = 0 ∧ 2 * z.dF + Dm ≤ s5ItemsDF cf + 1))
    (hs1 : (bf.map S5Item.deg).sum = (2 * M + 1) + sr + c₁)
    (hs2 : (bf.map S5Item.deg).sum + b₁ = (cf.map S5Item.deg).sum + c₁)
    (hsum_f : p + q + t = (2 * M + 1) + s5ItemsDF bf + s5ItemsDF cf + b₁ + c₁)
    (hsrc : sr + 3 ≤ M + c₁) (hsrb : sr + 3 ≤ M + b₁)
    (hub_b : 3 + sr + s5ItemsDF bf ≤ M + b₁)
    (hna3 : ¬ ((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1))
    (hsr : sr ≤ s5DcapAll bf cf ∨ M = 3)
    (hd : d = p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) :
    S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
  by_cases hlow : M + 1 ≤ t ∧ M ≤ p + q - 2
  swap
  · exact s5_originA_hi_regime_close hM3 hp2 hpq hq3 hqt hlow hb1 hc1 bf cf hbfl hcfl hbflex hcflex
      hbf_all hbf0 hcf_all hcf0 (fun h0 _ => by clear * - h0 hDm_ex hDm3; omega)
      hs1 hs2 hsum_f hsrc hsrb hsr hd
  rcases hlow with ⟨hMt1, hMpq⟩
  by_cases hb0_ok : Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF
  · exact s5_F3A_terminal_Dmge3_on_c hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl
      hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2 hbf_gap hcf_gap (Or.inl hb0_ok)
      hCap0 hCap_df hDm_ex hcf_dom_ex hcf_d2_top hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hd
  · have hcore_or : (∃ y ∈ cf, Dm ≤ s5ItemO y) ∧
        (∀ y ∈ cf, 0 < s5ItemO y → 3 ≤ y.deg ∧ Dm - 2 ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF + y.u1) ∨
        ∃ (B_hi C_hi : ℕ) (wb : S5Item), Dm ≤ 2 + B_hi + C_hi ∧ (∀ y ∈ cf, C_hi ≤ y.u1) ∧
          (C_hi = 0 ∨ ∃ y ∈ cf, 3 ≤ y.deg ∧ Dm + 1 ≤ y.dF) ∧
          (bf[0]'(s5_lt0_len hbfl hM3)).dF < B_hi ∧
          wb ∈ bf ∧ 3 ≤ wb.deg ∧ B_hi ≤ wb.dF ∧
          (B_hi + 1 ≤ wb.dF ∨ 4 ≤ wb.deg ∨ ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁) ∨
            3 ≤ (bf.filter (fun z => decide (1 ≤ z.dF))).length ∨
            (4 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg ∧
              ∀ it ∈ cf, it.deg = 3 → it.dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF)) := by
      rcases hDm_ex_b.resolve_left hb0_ok with ⟨wb, hwb_in, hwb_cond⟩ |
          ⟨B_hi, C_hi, hDm_BC, hChi_all, hO_ge3, ⟨y_dm, hydm_in, hydm_O⟩, hB0_or⟩
      · right; refine ⟨Dm - 2, 0, wb, by clear * - hDm3; omega, fun _ _ => Nat.zero_le _, Or.inl rfl,
          by clear * - hb0_ok; omega, hwb_in, ?_, ?_, ?_⟩
        · rcases hwb_cond with ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h3, _, _⟩
          · exact h3
          · clear * - h4; omega
          · exact h3
        · rcases hwb_cond with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h2, _⟩
          · clear * - h1; omega
          · exact h2
          · exact h2
        · rcases hwb_cond with ⟨_, h1⟩ | ⟨h4, _⟩ | ⟨_, _, h3df | hc4 | hb3⟩
          · exact Or.inl (by clear * - h1 hDm3; omega)
          · exact Or.inr (Or.inl h4)
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3df)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr hc4)))
          · exact Or.inr (Or.inr (Or.inl hb3))
      · by_cases hB0 : B_hi ≤ (bf[0]'(s5_lt0_len hbfl hM3)).dF
        · left; exact ⟨⟨y_dm, hydm_in, hydm_O⟩, fun y hy hOp =>
            ⟨hO_ge3 y hy hOp, by have := hChi_all y hy; clear * - hDm_BC hB0 this; omega⟩⟩
        · rcases hB0_or.resolve_left hB0 with ⟨wb, hwb_in, hwb3, hwb_B, hwb_4_or⟩
          right; refine ⟨B_hi, C_hi, wb, hDm_BC, hChi_all, ?_, by clear * - hB0; omega,
            hwb_in, hwb3, hwb_B, hwb_4_or.elim (fun h4 => Or.inr (Or.inl h4)) (fun h => Or.inr (Or.inr (Or.inl h)))⟩
          by_cases hC0 : C_hi = 0
          · exact Or.inl hC0
          · right
            have hy3 := hO_ge3 y_dm hydm_in (by clear * - hydm_O hDm3; omega)
            have hyu := hChi_all y_dm hydm_in
            have hsp := s5Item_dF_eq_u1_add_O y_dm (fun op hop => (hcf_ops y_dm hydm_in op hop).1)
            exact ⟨y_dm, hydm_in, hy3, by clear * - hydm_O hyu hC0 hsp; omega⟩
    rcases hcore_or with h_onc | ⟨B_hi, C_hi, wb, hDm_BC, hChi_all, hChi_or, hb0_lt_B, hwb_in, hwb3, hwb_B, hwb_str⟩
    · exact s5_F3A_terminal_Dmge3_on_c hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl
        hbflex hcflex hbf_all hcf_all hbf0 hcf0 hbf_op1 hcf_ops hbf_d2 hbf_gap hcf_gap (Or.inr h_onc)
        hCap0 hCap_df hDm_ex hcf_dom_ex hcf_d2_top hs1 hs2 hsum_f hsrc hsrb hub_b hna3 hsr hd
    have hbpw : List.Pairwise (fun a b => a.deg ≥ b.deg) bf := hbflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hcpw : List.Pairwise (fun a b => a.deg ≥ b.deg) cf := hcflex.imp (fun {a b} h => by dsimp only [s5LexItems] at h; omega)
    have hb2 : ∀ it ∈ bf, 2 ≤ it.deg := fun it hit => (hbf_all it hit).1
    have hc2 : ∀ it ∈ cf, 2 ≤ it.deg := fun it hit => (hcf_all it hit).1
    have hb_dom : ∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg := fun it hit => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hbpw (i := 0) (j := j + 1) (by omega) hi
    have hc_dom : ∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg := fun it hit => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      cases i with | zero => exact le_rfl | succ j => exact list_pairwise_ge_getElem hcpw (i := 0) (j := j + 1) (by omega) hi
    have hb_lb : ∀ it ∈ bf, (bf[M - 1]'(by clear * - hM3 hbfl; omega)).deg ≤ it.deg := fun it hit => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      by_cases he : i = M - 1; subst he; exact le_rfl
      exact list_pairwise_ge_getElem hbpw (i := i) (j := M - 1) (by clear * - hi he hbfl; omega) (by clear * - hM3 hbfl; omega)
    have hc_lb : ∀ it ∈ cf, (cf[M - 1]'(by clear * - hM3 hcfl; omega)).deg ≤ it.deg := fun it hit => by
      rcases List.getElem_of_mem hit with ⟨i, hi, rfl⟩
      by_cases he : i = M - 1; subst he; exact le_rfl
      exact list_pairwise_ge_getElem hcpw (i := i) (j := M - 1) (by clear * - hi he hcfl; omega) (by clear * - hM3 hcfl; omega)
    let xb := (bf[M - 1]'(by clear * - hM3 hbfl; omega)).deg
    let yc := (cf[M - 1]'(by clear * - hM3 hcfl; omega)).deg
    have hxb2 : 2 ≤ xb := hb2 _ (List.getElem_mem _)
    have hyc2 : 2 ≤ yc := hc2 _ (List.getElem_mem _)
    have hxb_sum : M * (xb - 2) ≤ 1 + sr + c₁ := by
      have h1 := list_length_mul_le_sum (L := bf.map (fun it => it.deg - 2)) (a := xb - 2)
        (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; have := hb_lb it hit; clear * - this; omega)
      have h2 := list_sum_sub2_items bf hb2
      simp [hbfl] at h1; clear * - h1 h2 hs1 hbfl; omega
    have hyc_sum : M * (yc - 2) ≤ 1 + sr + b₁ := by
      have h1 := list_length_mul_le_sum (L := cf.map (fun it => it.deg - 2)) (a := yc - 2)
        (fun x hx => by rcases List.mem_map.mp hx with ⟨it, hit, rfl⟩; have := hc_lb it hit; clear * - this; omega)
      have h2 := list_sum_sub2_items cf hc2
      simp [hcfl] at h1; clear * - h1 h2 hs1 hs2 hcfl; omega
    have hsum_dF : ∀ (L : List S5Item) (hL : L.length = M) (i : Fin (M - 1)),
        (L[0]'(s5_lt0_len hL hM3)).dF + (L[i.val + 1]'(s5_lt_succ_len hL i.isLt)).dF ≤ s5ItemsDF L := fun L hL i => by
      have h1 : (L.map S5Item.dF).sum = ∑ r : Fin M, (L[r.val]'(by clear * - r hL; omega)).dF := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro r hr _; simp
      dsimp only [s5ItemsDF]; rw [h1]
      have hle := Finset.sum_le_sum_of_subset (f := fun r : Fin M => (L[r.val]'(by clear * - r hL; omega)).dF)
        (Finset.subset_univ ({⟨0, by clear * - hM3; omega⟩, ⟨i.val + 1, by clear * - i; omega⟩} : Finset (Fin M)))
      rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hle; exact hle
    have hsum_dF3 : ∀ (L : List S5Item) (hL : L.length = M) (i j k : Fin M), i ≠ j → i ≠ k → j ≠ k →
        (L[i.val]'(by clear * - i hL; omega)).dF + (L[j.val]'(by clear * - j hL; omega)).dF +
        (L[k.val]'(by clear * - k hL; omega)).dF ≤ s5ItemsDF L := fun L hL i j k hij hik hjk => by
      have h1 : (L.map S5Item.dF).sum = ∑ r : Fin M, (L[r.val]'(by clear * - r hL; omega)).dF := by
        rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hL]); intro r hr _; simp
      dsimp only [s5ItemsDF]; rw [h1]
      have hle := Finset.sum_le_sum_of_subset (f := fun r : Fin M => (L[r.val]'(by clear * - r hL; omega)).dF)
        (Finset.subset_univ ({i, j, k} : Finset (Fin M)))
      rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at hle; clear * - hle; omega
    have h2D_b2 : ∀ i (hi : i < M), (bf[i]'(by clear * - hi hbfl; omega)).deg = 2 →
        2 * (bf[i]'(by clear * - hi hbfl; omega)).dF ≤ s5ItemsDF bf + 1 := fun i hi hd2 => by
      rcases hbf_d2 _ (List.getElem_mem _) hd2 with h0 | ⟨w, hw_er, hzw⟩
      · omega
      · have hms := Multiset.cons_erase (Multiset.mem_coe.mpr (List.getElem_mem (l := bf) (n := i) (by clear * - hi hbfl; omega)))
        have hsum := congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hms
        rw [Multiset.coe_erase] at hsum
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at hsum
        have hwle := List.le_sum_of_mem (List.mem_map_of_mem (f := S5Item.dF) hw_er)
        dsimp only [s5ItemsDF]; clear * - hsum hwle hzw; omega
    rcases List.getElem_of_mem hwb_in with ⟨kw, hkw, rfl⟩
    have hkw_pos : 0 < kw := by
      by_contra hz; have h0 : kw = 0 := by clear * - hz; omega
      subst h0; clear * - hb0_lt_B hwb_B; omega
    let Sb : Finset (Fin (M - 1)) := Finset.univ.filter (fun w : Fin (M - 1) => 3 ≤ (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).deg)
    have hSb_ne : Sb.Nonempty := ⟨⟨kw - 1, by clear * - hkw hbfl hkw_pos; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [show kw - 1 + 1 = kw by clear * - hkw_pos; omega] using hwb3⟩⟩
    rcases Finset.exists_max_image Sb (fun w : Fin (M - 1) =>
        2 * (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).dF +
        if 4 ≤ (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).deg then 1 else 0) hSb_ne with
      ⟨ub, hub_mem, hub_max⟩
    have hub_ge3 : 3 ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).deg := (Finset.mem_filter.mp hub_mem).2
    have hub_max' : ∀ w : Fin (M - 1), 3 ≤ (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).deg →
        (bf[w.val + 1]'(s5_lt_succ_len hbfl w.isLt)).dF ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF := fun w hw => by
      have h1 := hub_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
      split_ifs at h1 <;> (clear * - h1; omega)
    have hub_dm_pair : B_hi ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF ∧
        (B_hi + 1 ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF ∨
          4 ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).deg ∨
          ((∀ it ∈ bf, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁) ∨
          3 ≤ (bf.filter (fun z => decide (1 ≤ z.dF))).length ∨
          (4 ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg ∧
            ∀ it ∈ cf, it.deg = 3 → it.dF ≤ (cf[0]'(s5_lt0_len hcfl hM3)).dF)) := by
      have h1 := hub_max ⟨kw - 1, by clear * - hkw hbfl hkw_pos; omega⟩
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [show kw - 1 + 1 = kw by clear * - hkw_pos; omega] using hwb3⟩)
      dsimp only at h1; simp only [show kw - 1 + 1 = kw by clear * - hkw_pos; omega] at h1
      rcases hwb_str with hB1 | h4 | hge3 | h3df | hc4
      · split_ifs at h1 <;> exact ⟨by clear * - h1 hB1; omega, Or.inl (by clear * - h1 hB1; omega)⟩
      · simp only [h4, ↓reduceIte] at h1
        split_ifs at h1 with hub4
        · exact ⟨by clear * - h1 hwb_B; omega, Or.inr (Or.inl hub4)⟩
        · exact ⟨by clear * - h1 hwb_B; omega, Or.inl (by clear * - h1 hwb_B; omega)⟩
      · split_ifs at h1 <;> exact ⟨by clear * - h1 hwb_B; omega, Or.inr (Or.inr (Or.inl hge3))⟩
      · split_ifs at h1 <;> exact ⟨by clear * - h1 hwb_B; omega, Or.inr (Or.inr (Or.inr (Or.inl h3df)))⟩
      · split_ifs at h1 <;> exact ⟨by clear * - h1 hwb_B; omega, Or.inr (Or.inr (Or.inr (Or.inr hc4)))⟩
    have h3df_to_2tail : ∀ (b_sw : List S5Item) (hbswl : b_sw.length = M),
        (b_sw : Multiset S5Item) = (bf : Multiset S5Item) →
        3 ≤ (bf.filter (fun z => decide (1 ≤ z.dF))).length →
        ∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
          1 ≤ (b_sw[u1.val + 1]'(s5_lt_succ_len hbswl u1.isLt)).dF ∧
          1 ≤ (b_sw[u2.val + 1]'(s5_lt_succ_len hbswl u2.isLt)).dF := by
      intro b_sw hbswl hbswms h3df
      have hfl3 : 3 ≤ (b_sw.filter (fun z => decide (1 ≤ z.dF))).length := by
        let P : S5Item → Prop := fun z => 1 ≤ z.dF
        have h1 := congrArg (fun m : Multiset S5Item => (m.filter P).card) hbswms
        rw [Multiset.filter_coe, Multiset.filter_coe, Multiset.coe_card, Multiset.coe_card] at h1
        dsimp only [P] at h1; rw [h1]; exact h3df
      let S1 : Finset (Fin (M - 1)) := Finset.univ.filter (fun u : Fin (M - 1) => 1 ≤ (b_sw[u.val + 1]'(s5_lt_succ_len hbswl u.isLt)).dF)
      have hS1_card : 2 ≤ S1.card := by
        cases hb : b_sw with
        | nil => simp [hb] at hbswl; clear * - hbswl hM3; omega
        | cons a tl =>
          have htl_len : tl.length = M - 1 := by simp [hb] at hbswl; clear * - hbswl hM3; omega
          have htl2 : 2 ≤ (tl.filter (fun z => decide (1 ≤ z.dF))).length := by
            rw [hb, List.filter_cons] at hfl3
            split_ifs at hfl3
            · simp only [List.length_cons] at hfl3; clear * - hfl3; omega
            · clear * - hfl3; omega
          have hcard_eq : (tl.filter (fun z => decide (1 ≤ z.dF))).length = S1.card := by
            have h1 : (tl.filter (fun z => decide (1 ≤ z.dF))).length =
                ∑ u : Fin (M - 1), if 1 ≤ (b_sw[u.val + 1]'(s5_lt_succ_len hbswl u.isLt)).dF then 1 else 0 := by
              have hof : tl = List.ofFn (fun u : Fin (M - 1) => b_sw[u.val + 1]'(s5_lt_succ_len hbswl u.isLt)) := by
                apply List.ext_getElem (by simp [htl_len]); intro i hi _; simp [hb]
              have hsum_filt : ∀ (L : List S5Item), (L.filter (fun z => decide (1 ≤ z.dF))).length =
                  (L.map (fun z => if 1 ≤ z.dF then 1 else 0)).sum := by
                intro L; induction L with | nil => rfl | cons x xs ih =>
                  simp only [List.map_cons, List.sum_cons]
                  by_cases hx : 1 ≤ x.dF
                  · rw [List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; exact hx), if_pos hx, List.length_cons, ih]; omega
                  · rw [List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact hx), if_neg hx, zero_add, ih]
              rw [hsum_filt, hof, List.map_ofFn, List.sum_ofFn]; rfl
            rw [h1, Finset.card_filter]
          clear * - htl2 hcard_eq; omega
      have hS1_gt1 : 1 < S1.card := by clear * - hS1_card; omega
      rcases Finset.one_lt_card.mp hS1_gt1 with ⟨u1, hu1, u2, hu2, hne⟩
      exact ⟨u1, u2, hne, (Finset.mem_filter.mp hu1).2, (Finset.mem_filter.mp hu2).2⟩
    have hub_dm1 : B_hi ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF := hub_dm_pair.1
    have hub_gt : (bf[0]'(s5_lt0_len hbfl hM3)).dF < (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF := by
      clear * - hb0_lt_B hub_dm1; omega
    have hub_gap : (bf[0]'(s5_lt0_len hbfl hM3)).deg ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).deg + yc :=
      hbf_gap _ (List.getElem_mem _) hub_ge3 hub_gt
    have hSc_ne : (Finset.univ.filter (fun i : Fin M => 3 ≤ (cf[i.val]'(by clear * - i hcfl; omega)).deg)).Nonempty :=
      ⟨⟨0, by clear * - hM3; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcf0⟩⟩
    rcases Finset.exists_max_image _ (fun i : Fin M => (cf[i.val]'(by clear * - i hcfl; omega)).dF) hSc_ne with
      ⟨ic_raw, hic_raw_mem, hic_raw_max⟩
    let ic0 : Fin M := if (cf[0]'(s5_lt0_len hcfl hM3)).dF = (cf[ic_raw.val]'(by clear * - ic_raw hcfl; omega)).dF
      then ⟨0, by clear * - hM3; omega⟩ else ic_raw
    have hic0_df_eq : (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF = (cf[ic_raw.val]'(by clear * - ic_raw hcfl; omega)).dF := by
      dsimp only [ic0]; split_ifs with h; exact h; rfl
    have hic0_ge3 : 3 ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).deg := by
      dsimp only [ic0]; split_ifs; exact hcf0; exact (Finset.mem_filter.mp hic_raw_mem).2
    have hic0_max' : ∀ j : Fin M, 3 ≤ (cf[j.val]'(by clear * - j hcfl; omega)).deg →
        (cf[j.val]'(by clear * - j hcfl; omega)).dF ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF := fun j hj => by
      rw [hic0_df_eq]; exact hic_raw_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    have hic0_dom_all : ∀ j : Fin M, (cf[j.val]'(by clear * - j hcfl; omega)).dF ≤
        (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF + Dm ∨
        ((cf[j.val]'(by clear * - j hcfl; omega)).deg = 2 ∧
          s5ItemO (cf[j.val]'(by clear * - j hcfl; omega)) = 0 ∧
          2 * (cf[j.val]'(by clear * - j hcfl; omega)).dF + Dm ≤ s5ItemsDF cf + 1) := fun j => by
      rcases hcf_dom_ex _ (List.getElem_mem (n := j.val) (by clear * - j hcfl; omega)) with ⟨w, hw_in, hw3, hle⟩ | h2
      · left; rcases List.getElem_of_mem hw_in with ⟨k, hk, rfl⟩
        have h1 := hic0_max' ⟨k, by clear * - hk hcfl; omega⟩ hw3; dsimp only at h1; clear * - hle h1; omega
      · exact Or.inr h2
    have hCic_or_B : Dm + 1 ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF ∨
        Dm - 2 ≤ (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).dF := by
      rcases hChi_or with hC0 | ⟨y, hy_in, hy3, hy_df⟩
      · right; clear * - hDm_BC hC0 hub_dm1; omega
      · left; rcases List.getElem_of_mem hy_in with ⟨k, hk, rfl⟩
        have h1 := hic0_max' ⟨k, by clear * - hk hcfl; omega⟩ hy3; dsimp only at h1; clear * - h1 hy_df; omega
    have hsr_b : (sr ≤ s5DcapAll bf cf ∨ M = 3) ∧
        (M = 3 → sr ≤ b₁ ∧ sr ≤ c₁ ∧ (cf[1]'(s5_lt1_len hcfl hM3)).deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg ∧
          (cf[2]'(by clear * - hM3 hcfl; omega)).deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg) :=
      ⟨hsr, fun h3 => ⟨by clear * - hsrb h3; omega, by clear * - hsrc h3; omega, hc_dom _ (List.getElem_mem _), hc_dom _ (List.getElem_mem _)⟩⟩
    have hsr_both : sr ≤ s5DcapAll bf cf ∨
        (M = 3 ∧ sr ≤ b₁ ∧ sr ≤ c₁ ∧ (∀ it ∈ bf, it.deg ≤ (bf[0]'(s5_lt0_len hbfl hM3)).deg) ∧
          (∀ it ∈ cf, it.deg ≤ (cf[0]'(s5_lt0_len hcfl hM3)).deg)) := by
      rcases hsr with h | h; exact Or.inl h; exact Or.inr ⟨h, by clear * - hsrb h; omega, by clear * - hsrc h; omega, hb_dom, hc_dom⟩
    have hclose_pair : ∀ (b_sw c_sw : List S5Item) (d00' ds' de' eb0' ec0' : ℕ) (js' je' : Fin (M - 1))
        (di0 ebi0 eci0 : List ℕ) (hbswl : b_sw.length = M) (hcswl : c_sw.length = M)
        (hdil0 : di0.length = M - 1) (hebl0 : ebi0.length = M - 1) (hecl0 : eci0.length = M - 1),
        (b_sw : Multiset S5Item) = (bf : Multiset S5Item) → (c_sw : Multiset S5Item) = (cf : Multiset S5Item) →
        b_sw[0]'(s5_lt0_len hbswl hM3) = bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt) →
        c_sw[0]'(s5_lt0_len hcswl hM3) = cf[ic0.val]'(by clear * - ic0 hcfl; omega) →
        b_sw[ub.val + 1]'(s5_lt_succ_len hbswl ub.isLt) = bf[0]'(s5_lt0_len hbfl hM3) →
        (∀ v : Fin (M - 1), v ≠ ub → b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt) = bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt)) →
        ((c_sw[0]'(s5_lt0_len hcswl hM3) = cf[0]'(s5_lt0_len hcfl hM3)) ∨
          (c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt) = cf[0]'(s5_lt0_len hcfl hM3) ∧
            (cf[0]'(s5_lt0_len hcfl hM3)).dF < (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF)) →
        (ic0.val = 0 ∨ (cf[0]'(s5_lt0_len hcfl hM3)).dF < (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF) →
        (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).deg + xb →
        ((c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).dF ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF ∨
          ((c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).deg = 2 ∧
            (2 * (c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).dF ≤ s5ItemsDF cf ∨ 3 ≤ xb))) →
        d00' + ds' + de' + di0.sum = sr →
        3 + d00' + ds' + eb0' = (b_sw[0]'(s5_lt0_len hbswl hM3)).deg →
        3 + d00' + de' + ec0' = (c_sw[0]'(s5_lt0_len hcswl hM3)).deg →
        (∀ i (hi : i < M - 1),
          2 + di0[i]'(hdil0.symm ▸ hi) + (if i = je'.val then de' else 0) + ebi0[i]'(hebl0.symm ▸ hi) =
            (b_sw[i + 1]'(s5_succ_lt hbswl hi)).deg ∧
          2 + di0[i]'(hdil0.symm ▸ hi) + (if i = js'.val then ds' else 0) + eci0[i]'(hecl0.symm ▸ hi) =
            (c_sw[i + 1]'(s5_succ_lt hcswl hi)).deg) →
        eb0' + ebi0.sum = c₁ → ec0' + eci0.sum = b₁ →
        (0 < ds' → 0 < de' → js' ≠ je') →
        (0 < d00' + ds' + de' → ∀ i (hi : i < M - 1), ebi0[i]'(hebl0.symm ▸ hi) = 0 ∨ eci0[i]'(hecl0.symm ▸ hi) = 0) →
        S5Dmge3Cert (d) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
      intro b_sw c_sw d00' ds' de' eb0' ec0' js' je' di0 ebi0 eci0 hbswl hcswl hdil0 hebl0 hecl0
        hbswms hcswms hbsw0 hcsw0 hbsw_ub hbsw_ne hic_c0_or_ub hic_gt_or0 hic_gap hc_ub_ok hdt0 hb0e' hc0e' hpt0 hebt0 hect0 hne' hxor0
      rcases s5_rebalance_alloc hM3 b_sw c_sw hbswl hcswl js' je' di0 ebi0 eci0 hdil0 hebl0 hecl0
          hdt0 hpt0 hebt0 hect0 hxor0 with
        ⟨di', ebi', eci', hdil', hebl', hecl', hdt', hpt', hebt', hect', hxor', hbal'⟩
      have hms_w : s5ItemsWMs b_sw = s5ItemsWMs bf := by
        simpa only [s5ItemsWMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbw)) hbswms
      have hms_c : s5ItemsCMs c_sw = s5ItemsCMs cf := by
        simpa only [s5ItemsCMs, Multiset.map_coe] using congrArg (fun m : Multiset S5Item => m.map (fun it => it.deg + it.dbc)) hcswms
      have hms_be_b : s5ItemsBExt b_sw = s5ItemsBExt bf := by
        simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hbswms
      have hms_ce_b : s5ItemsCExt b_sw = s5ItemsCExt bf := by
        simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hbswms
      have hms_be_c : s5ItemsBExt c_sw = s5ItemsBExt cf := by
        simpa only [s5ItemsBExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.bExt).sum) hcswms
      have hms_ce_c : s5ItemsCExt c_sw = s5ItemsCExt cf := by
        simpa only [s5ItemsCExt, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.cExt).sum) hcswms
      have hms_df_b : s5ItemsDF b_sw = s5ItemsDF bf := by
        simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hbswms
      have hms_df_c : s5ItemsDF c_sw = s5ItemsDF cf := by
        simpa only [s5ItemsDF, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.dF).sum) hcswms
      have hms_ds_b : s5ItemsDS b_sw = s5ItemsDS bf := by
        simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hbswms
      have hms_ds_c : s5ItemsDS c_sw = s5ItemsDS cf := by
        simpa only [s5ItemsDS, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.ds).sum) hcswms
      have hms_u1_c : s5ItemsU1 c_sw = s5ItemsU1 cf := by
        simpa only [s5ItemsU1, Multiset.map_coe, Multiset.sum_coe] using congrArg (fun m : Multiset S5Item => (m.map S5Item.u1).sum) hcswms
      have hbsw_sub : ∀ it ∈ b_sw, it ∈ bf := fun it hit => Multiset.mem_coe.mp (hbswms ▸ Multiset.mem_coe.mpr hit)
      have hcsw_sub : ∀ it ∈ c_sw, it ∈ cf := fun it hit => Multiset.mem_coe.mp (hcswms ▸ Multiset.mem_coe.mpr hit)
      have hcost := s5_F3A_dmge3_bswap_cost hM3 hp2 hpq hq3 hqt hMt1 hb1 hc1 hDm3 bf cf hbfl hcfl hb2 hc2
        hb_dom hc_dom hb_lb hc_lb hxb2 hyc2 hxb_sum hyc_sum hsum_f hCap_df hDm_ex hsrc hsrb hub_b h2D_b2
        ic0 hic0_max' ub hCic_or_B hic0_dom_all hic_gap hub_gt hub_max' hub_gap
        b_sw c_sw hbswl hcswl hbsw_sub hcsw_sub hms_df_c hbsw0 hcsw0 hbsw_ub hbsw_ne hic_c0_or_ub hc_ub_ok
        js' je' di' ebi' eci' hdil' hebl' hecl' hdt' hb0e' hc0e' hpt' hebt' hect' hxor' hbal'
      have hO_sw : ∀ v : Fin (M - 1), ((c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤
          (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + Dm ∨
          ((c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg = 2 ∧
            s5ItemO (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)) = 0 ∧
            2 * (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF + Dm ≤ s5ItemsDF c_sw + 1)) ∧
          (Dm - 2 ≤ (b_sw[0]'(s5_lt0_len hbswl hM3)).dF ∨ s5ItemO (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)) ≤
            s5ItemO (c_sw[0]'(s5_lt0_len hcswl hM3)) +
            (max (Dm - 2) ((b_sw[0]'(s5_lt0_len hbswl hM3)).dF + (c_sw[0]'(s5_lt0_len hcswl hM3)).u1) - (Dm - 2)) + Dm) := fun v => by
        have hdom_or : (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF ≤ (c_sw[0]'(s5_lt0_len hcswl hM3)).dF + Dm ∨
            ((c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).deg = 2 ∧
              s5ItemO (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)) = 0 ∧
              2 * (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt)).dF + Dm ≤ s5ItemsDF c_sw + 1) := by
          rw [hcsw0, hms_df_c]; rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega))) with ⟨k, hk, hk_eq⟩
          rw [← hk_eq]; exact hic0_dom_all ⟨k, by clear * - hk hcfl; omega⟩
        refine ⟨hdom_or, Or.inr ?_⟩
        rcases hdom_or with hdom | ⟨_, hO0, _⟩
        · have hspv := s5Item_dF_eq_u1_add_O (c_sw[v.val + 1]'(s5_lt_succ_len hcswl v.isLt))
            (fun op hop => (hcf_ops _ (hcsw_sub _ (List.getElem_mem _)) op hop).1)
          have hsp0 := s5Item_dF_eq_u1_add_O (c_sw[0]'(s5_lt0_len hcswl hM3))
            (fun op hop => (hcf_ops _ (hcsw_sub _ (List.getElem_mem _)) op hop).1)
          have hCv := hChi_all _ (hcsw_sub _ (List.getElem_mem (n := v.val + 1) (by clear * - v hcswl; omega)))
          rw [hbsw0]; clear * - hdom hspv hsp0 hCv hub_dm1 hDm_BC; omega
        · rw [hO0]; omega
      have hna3' : ¬ ((∀ it ∈ b_sw, it.deg = 3) ∧ (∀ it ∈ c_sw, it.deg = 3) ∧ sr = M - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
        rintro ⟨h1, h2, h3, h4, h5⟩
        exact hna3 ⟨fun it hit => h1 it (Multiset.mem_coe.mp (hbswms.symm ▸ Multiset.mem_coe.mpr hit)),
          fun it hit => h2 it (Multiset.mem_coe.mp (hcswms.symm ▸ Multiset.mem_coe.mpr hit)), h3, h4, h5⟩
      have hstr_sw : (Dm - 1 ≤ (b_sw[0]'(s5_lt0 hbswl hM3)).dF + (c_sw[0]'(s5_lt0 hcswl hM3)).u1 ∧
          (Dm - 1 ≤ (b_sw[0]'(s5_lt0 hbswl hM3)).dF ∨
            ∀ u : Fin (M - 1), s5ItemO (c_sw[u.val + 1]'(s5_succ_lt hcswl u.isLt)) ≤
              s5ItemO (c_sw[0]'(s5_lt0 hcswl hM3)) +
              ((b_sw[0]'(s5_lt0 hbswl hM3)).dF + (c_sw[0]'(s5_lt0 hcswl hM3)).u1 - 1 - (Dm - 2)) + Dm)) ∨
          4 ≤ (b_sw[0]'(s5_lt0 hbswl hM3)).deg ∨
          4 ≤ (c_sw[0]'(s5_lt0 hcswl hM3)).deg ∨
          (((∀ it ∈ b_sw, 3 ≤ it.deg) ∧ 3 ≤ b₁ + c₁ ∧
            ∀ u : Fin (M - 1), 3 ≤ (c_sw[u.val + 1]'(s5_succ_lt hcswl u.isLt)).deg →
              (c_sw[u.val + 1]'(s5_succ_lt hcswl u.isLt)).dF ≤ (c_sw[0]'(s5_lt0 hcswl hM3)).dF) ∨
          (∃ u1 u2 : Fin (M - 1), u1 ≠ u2 ∧
            1 ≤ (b_sw[u1.val + 1]'(s5_succ_lt hbswl u1.isLt)).dF ∧
            1 ≤ (b_sw[u2.val + 1]'(s5_succ_lt hbswl u2.isLt)).dF)) := by
        rcases hub_dm_pair.2 with hB1 | h4 | ⟨hb3, hE3⟩ | h3df | ⟨hc0_4, hc3_le⟩
        · left
          refine ⟨by rw [hbsw0]; have hC0 := hChi_all _ (hcsw_sub _ (List.getElem_mem (n := 0) (by clear * - hM3 hcswl; omega))); clear * - hB1 hC0 hDm_BC; omega,
            Or.inr (fun u => by
              rcases (hO_sw u).1 with hdom | ⟨_, hO0, _⟩
              · have hspv := s5Item_dF_eq_u1_add_O (c_sw[u.val + 1]'(s5_lt_succ_len hcswl u.isLt))
                  (fun op hop => (hcf_ops _ (hcsw_sub _ (List.getElem_mem _)) op hop).1)
                have hsp0 := s5Item_dF_eq_u1_add_O (c_sw[0]'(s5_lt0_len hcswl hM3))
                  (fun op hop => (hcf_ops _ (hcsw_sub _ (List.getElem_mem _)) op hop).1)
                have hCv := hChi_all _ (hcsw_sub _ (List.getElem_mem (n := u.val + 1) (by clear * - u hcswl; omega)))
                rw [hbsw0]; clear * - hdom hspv hsp0 hCv hB1 hDm_BC hDm3; omega
              · rw [hO0]; omega)⟩
        · right; left; rw [hbsw0]; exact h4
        · right; right; right; left
          refine ⟨fun it hit => hb3 it (hbsw_sub it hit), hE3, fun u hu3 => ?_⟩
          rw [hcsw0]; rcases List.getElem_of_mem (hcsw_sub _ (List.getElem_mem (n := u.val + 1) (by clear * - u hcswl; omega))) with ⟨k, hk, hk_eq⟩
          rw [← hk_eq] at hu3 ⊢; exact hic0_max' ⟨k, by clear * - hk hcfl; omega⟩ hu3
        · right; right; right; right; exact h3df_to_2tail b_sw hbswl hbswms h3df
        · right; right; left; rw [hcsw0]
          by_cases h3 : (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).deg = 3
          · rcases hic_gt_or0 with hic0' | hic_gt
            · simpa [hic0'] using hc0_4
            · exfalso; have hle := hc3_le _ (List.getElem_mem _) h3; clear * - hle hic_gt; omega
          · clear * - hic0_ge3 h3; omega
      rw [← hbswms, ← hcswms]
      exact s5_F3A_dmge3_close_alloc (d := d) hM3 hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 b_sw c_sw hbswl hcswl
          (fun it hit => hbf_all it (hbsw_sub it hit)) (fun it hit => hcf_all it (hcsw_sub it hit))
          (fun it hit => hbf_op1 it (hbsw_sub it hit)) (fun it hit => hcf_ops it (hcsw_sub it hit))
          (fun z hz hz2 => by
            rcases hbf_d2 z (hbsw_sub z hz) hz2 with h0 | ⟨w, hw_er, hzw⟩
            · exact Or.inl h0
            · exact Or.inr ⟨w, Multiset.mem_coe.mp (by rw [← Multiset.coe_erase, hbswms, Multiset.coe_erase]; exact Multiset.mem_coe.mpr hw_er), hzw⟩)
          (by rw [hms_df_b, hms_u1_c]
              have h1 := hCap0.1
              have h2 := hCap0.2 _ (hbsw_sub _ (List.getElem_mem (l := b_sw) (n := 0) (by clear * - hM3 hbswl; omega)))
                _ (hcsw_sub _ (List.getElem_mem (l := c_sw) (n := 0) (by clear * - hM3 hcswl; omega)))
              clear * - h1 h2 hDm3; omega)
          (by rw [hms_df_b, hms_df_c]; exact hCap_df) (by rw [hms_df_c]; exact hDm_ex) hO_sw
          (Or.inr (Or.inr (Or.inr hstr_sw))) (Or.inr hstr_sw) (by rw [hms_df_b]; exact hub_b) hna3'
          js' je' di' ebi' eci' hdil' hebl' hecl'
          (Or.inl (by rw [hbsw0]; have hC0 := hChi_all _ (hcsw_sub _ (List.getElem_mem (n := 0) (by clear * - hM3 hcswl; omega))); clear * - hub_dm1 hC0 hDm_BC; omega))
          hdt' hb0e' hc0e' hpt' hebt' hect' hne' hxor'
          (by rw [hms_df_b, hms_df_c]; exact hsum_f) hcost (by rw [hms_ds_b, hms_ds_c]; exact hd)
    by_cases hic0_z : ic0.val = 0
    · rcases s5_hub_swap_b_xor bf cf hM3 hbfl hcfl hb2 hbf0 hc2 hcf0 hs1 hs2 hsr_b ub hub_ge3 with
        ⟨d00', ds', de', js', je', di0, ebi0, eci0, eb0', ec0', hdil0, hebl0, hecl0,
         hbswl, hbswms, hbsw0, hbswk, hbswo, hdt0, hb0e', hc0e', hpt0, hebt0, hect0, hne', hxor0⟩
      set b_sw := bf.swap 0 (ub.val + 1)
      have hbsw_ne : ∀ v : Fin (M - 1), v ≠ ub → b_sw[v.val + 1]'(s5_lt_succ_len hbswl v.isLt) = bf[v.val + 1]'(s5_lt_succ_len hbfl v.isLt) :=
        fun v hv => hbswo (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hv (Fin.ext (by clear * - h; omega)))
      have hic0_gap0 : (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).deg + xb := by
        have hdeg : (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).deg = (cf[0]'(s5_lt0_len hcfl hM3)).deg := by simp only [hic0_z]
        clear * - hdeg; omega
      by_cases hsw_c : (cf[ub.val + 1]'(s5_lt_succ_len hcfl ub.isLt)).deg = 2 ∧ ub.val < M - 2
      · set c_sw := cf.swap (ub.val + 1) (M - 1)
        have hcswl : c_sw.length = M := by simp [c_sw, hcfl]
        have hcswms : (c_sw : Multiset S5Item) = (cf : Multiset S5Item) :=
          Multiset.coe_eq_coe.mpr (List.swap_perm cf (ub.val + 1) (M - 1))
        have hc_last2 : (cf[M - 1]'(by clear * - hM3 hcfl; omega)).deg = 2 := by
          have hle := list_pairwise_ge_getElem hcpw (i := ub.val + 1) (j := M - 1) (by clear * - hsw_c; omega) (by clear * - hM3 hcfl; omega)
          have hge := hc2 _ (List.getElem_mem (l := cf) (n := M - 1) (by clear * - hM3 hcfl; omega))
          clear * - hle hge hsw_c; omega
        have hcsw0 : c_sw[0]'(s5_lt0_len hcswl hM3) = cf[0]'(s5_lt0_len hcfl hM3) := by
          dsimp only [c_sw]
          rw [List.getElem_swap_of_ne (by omega) (by clear * - hM3; omega)]
        have hcsw_ub : c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt) = cf[M - 1]'(by clear * - hM3 hcfl; omega) := by
          dsimp only [c_sw]
          rw [List.getElem_swap_left, dif_pos (by clear * - hM3 hcfl; omega)]
        have hcsw_deg : ∀ k (hk : k < M), (c_sw[k]'(by clear * - hk hcswl; omega)).deg = (cf[k]'(by clear * - hk hcfl; omega)).deg := fun k hk => by
          dsimp only [c_sw]
          by_cases hk1 : k = ub.val + 1
          · subst hk1; rw [List.getElem_swap_left, dif_pos (by clear * - hM3 hcfl; omega), hc_last2, hsw_c.1]
          · by_cases hk2 : k = M - 1
            · subst hk2; rw [List.getElem_swap_right, dif_pos (by clear * - ub hcfl; omega), hsw_c.1, hc_last2]
            · rw [List.getElem_swap_of_ne hk1 hk2]
        have h2c_ub : 2 * (c_sw[ub.val + 1]'(s5_lt_succ_len hcswl ub.isLt)).dF ≤ s5ItemsDF cf := by
          rw [hcsw_ub]
          have hrel := List.pairwise_iff_getElem.mp hcflex (ub.val + 1) (M - 1)
            (by clear * - ub hcfl; omega) (by clear * - hM3 hcfl; omega) (by clear * - hsw_c; omega)
          dsimp only [s5LexItems] at hrel
          have hdf_le : (cf[M - 1]'(by clear * - hM3 hcfl; omega)).dF ≤ (cf[ub.val + 1]'(s5_lt_succ_len hcfl ub.isLt)).dF := by
            clear * - hrel hsw_c hc_last2; omega
          have hsum2 : (cf[ub.val + 1]'(s5_lt_succ_len hcfl ub.isLt)).dF + (cf[M - 1]'(by clear * - hM3 hcfl; omega)).dF ≤ s5ItemsDF cf := by
            have hof : s5ItemsDF cf = ∑ j : Fin M, (cf[j.val]'(by clear * - j hcfl; omega)).dF := by
              dsimp only [s5ItemsDF]; rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp [hcfl]); intro j hj _; simp
            rw [hof]
            have hle := Finset.sum_le_sum_of_subset (f := fun j : Fin M => (cf[j.val]'(by clear * - j hcfl; omega)).dF)
              (Finset.subset_univ ({⟨ub.val + 1, by clear * - ub; omega⟩, ⟨M - 1, by clear * - hM3; omega⟩} : Finset (Fin M)))
            rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this; clear * - this hsw_c; omega)] at hle
            exact hle
          clear * - hdf_le hsum2; omega
        exact hclose_pair b_sw c_sw d00' ds' de' eb0' ec0' js' je' di0 ebi0 eci0 hbswl hcswl hdil0 hebl0 hecl0
          hbswms hcswms hbsw0 (by rw [hcsw0]; simp [hic0_z]) hbswk hbsw_ne (Or.inl hcsw0) (Or.inl hic0_z)
          hic0_gap0 (Or.inr ⟨by rw [hcsw_ub]; exact hc_last2, Or.inl h2c_ub⟩)
          hdt0 hb0e' (by rw [hcsw0]; exact hc0e')
          (fun i hi => ⟨(hpt0 i hi).1, by rw [hcsw_deg (i + 1) (by clear * - hi; omega)]; exact (hpt0 i hi).2⟩)
          hebt0 hect0 hne' hxor0
      · have hc_ub_ok : (cf[ub.val + 1]'(s5_lt_succ_len hcfl ub.isLt)).dF ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF ∨
            ((cf[ub.val + 1]'(s5_lt_succ_len hcfl ub.isLt)).deg = 2 ∧
              (2 * (cf[ub.val + 1]'(s5_lt_succ_len hcfl ub.isLt)).dF ≤ s5ItemsDF cf ∨ 3 ≤ xb)) := by
          by_cases h2 : (cf[ub.val + 1]'(s5_lt_succ_len hcfl ub.isLt)).deg = 2
          · right; refine ⟨h2, Or.inr ?_⟩
            have hub_last : ub.val + 1 = M - 1 := by clear * - hsw_c h2 ub hM3; omega
            have hdeg_eq : (bf[M - 1]'(by clear * - hM3 hbfl; omega)).deg = (bf[ub.val + 1]'(s5_lt_succ_len hbfl ub.isLt)).deg := by
              simp only [hub_last]
            dsimp only [xb]; rw [hdeg_eq]; exact hub_ge3
          · left; exact hic0_max' ⟨ub.val + 1, by clear * - ub; omega⟩ (by have := hc2 (cf[ub.val + 1]'(s5_lt_succ_len hcfl ub.isLt)) (List.getElem_mem _); dsimp only; clear * - this h2; omega)
        exact hclose_pair b_sw cf d00' ds' de' eb0' ec0' js' je' di0 ebi0 eci0 hbswl hcfl hdil0 hebl0 hecl0
          hbswms rfl hbsw0 (by simp [hic0_z]) hbswk hbsw_ne (Or.inl rfl) (Or.inl hic0_z)
          hic0_gap0 hc_ub_ok hdt0 hb0e' hc0e' hpt0 hebt0 hect0 hne' hxor0
    · have hic0_pos : 0 < ic0.val := by clear * - hic0_z; omega
      have hic0_gt0 : (cf[0]'(s5_lt0_len hcfl hM3)).dF < (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).dF := by
        have hne_df : (cf[0]'(s5_lt0_len hcfl hM3)).dF ≠ (cf[ic_raw.val]'(by clear * - ic_raw hcfl; omega)).dF := by
          intro heq; dsimp only [ic0] at hic0_z; rw [if_pos heq] at hic0_z; simp at hic0_z
        have hle := hic0_max' ⟨0, by clear * - hM3; omega⟩ hcf0
        dsimp only at hle; rw [hic0_df_eq] at hle ⊢; clear * - hle hne_df; omega
      have hic_gap : (cf[0]'(s5_lt0_len hcfl hM3)).deg ≤ (cf[ic0.val]'(by clear * - ic0 hcfl; omega)).deg + xb :=
        hcf_gap _ (List.getElem_mem _) hic0_ge3 (Or.inr ⟨hb0_ok, hic0_gt0⟩)
      let uc : Fin (M - 1) := ⟨ic0.val - 1, by clear * - ic0 hic0_pos; omega⟩
      have huc_eq : uc.val + 1 = ic0.val := by dsimp only [uc]; clear * - hic0_pos; omega
      rcases s5_hub_swap_bc_both bf cf hM3 hbfl hcfl hb2 hbf0 hc2 hcf0 hs1 hs2 hsr_both ub uc hub_ge3
          (by simpa [huc_eq] using hic0_ge3) with
        ⟨b_sw, c_sw, d00', ds', de', js', je', di0, ebi0, eci0, eb0', ec0', hbswl, hcswl, hdil0, hebl0, hecl0,
         hbswms, hcswms, hbsw0, hcsw0, hbsw_ub, hcsw_ub, hsw_uc, hsw_oth, hdt0, hb0e', hc0e', hpt0, hebt0, hect0, hne', hxor0⟩
      exact hclose_pair b_sw c_sw d00' ds' de' eb0' ec0' js' je' di0 ebi0 eci0 hbswl hcswl hdil0 hebl0 hecl0
        hbswms hcswms hbsw0 (by rw [hcsw0]; congr 1) hbsw_ub
        (fun v hv => by
          by_cases hvuc : v = uc
          · subst hvuc; exact (hsw_uc (Ne.symm hv)).1
          · exact (hsw_oth (v.val + 1) (by clear * - v; omega) (by omega) (fun h => hv (Fin.ext (by clear * - h; omega)))
              (fun h => hvuc (Fin.ext (by clear * - h; omega)))).1)
        (Or.inr ⟨hcsw_ub, hic0_gt0⟩) (Or.inr hic0_gt0) hic_gap
        (Or.inl (by rw [hcsw_ub]; exact hic0_max' ⟨0, by clear * - hM3; omega⟩ hcf0))
        hdt0 hb0e' hc0e' hpt0 hebt0 hect0 hne' hxor0


private lemma fin_sum_eq_list_map_sum {α β : Type*} [AddCommMonoid β] {M : ℕ} (f : Fin M → α) (g : α → β) :
    (∑ i : Fin M, g (f i)) = ((List.ofFn f).map g).sum := by
  rw [List.map_ofFn, List.sum_ofFn]; rfl

private theorem main_proof : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro n p q t sr b₁ c₁ Dm B C a O
  dsimp only
  intro hp2 hpq hq3 hqt hMt1 hMpq hb1 hc1 hDm3 hBCO hlex hB0 hC0 hB2 hBgap hCgap hhub
    hCap1 hCap2 hCapdf hDmex hC2 hs1 hs2 hsumf hsrc hubb hna3 hsr
  let bi (i : Fin (n + 3)) : S5Item := ⟨B i, List.replicate (a i) (S5Op.attachC 2 [])⟩
  let ci (i : Fin (n + 3)) : S5Item := ⟨C i, (O i).map (mkDummyOp false)⟩
  let bf : List S5Item := List.ofFn bi
  let cf : List S5Item := List.ofFn ci
  have hbfl : bf.length = n + 3 := List.length_ofFn
  have hcfl : cf.length = n + 3 := List.length_ofFn
  have hM3 : 3 ≤ n + 3 := by omega
  have hrep_v : ∀ m, s5OpsValid true (List.replicate m (S5Op.attachC 2 [])) := fun m => by
    induction m with | zero => trivial | succ m ih => exact ⟨rfl, ⟨le_rfl, trivial⟩, ih⟩
  have hrep_df : ∀ m, s5OpsDF (List.replicate m (S5Op.attachC 2 [])) = m := fun m => by
    induction m with | zero => rfl | succ m ih => simp only [List.replicate_succ, s5OpsDF, s5OpDF, add_zero, ih]; omega
  have hbi_df : ∀ i, (bi i).dF = a i := fun i => hrep_df (a i)
  have hci_p : ∀ i, s5OpsValid false (ci i).ops ∧ (ci i).ops.map s5OpDF = O i := fun i => by
    have h := mkDummyOps_props false (O i) (fun x hx => ((hBCO i).2.2 x hx).1)
    exact ⟨h.1, h.2.1⟩
  have hOps_df : ∀ ops, s5OpsDF ops = (ops.map s5OpDF).sum := fun ops => by
    induction ops with | nil => rfl | cons x tl ih => simp [s5OpsDF, ih]
  have hOps_u1 : ∀ (ops : List S5Op), (ops.filter (fun op => decide (s5OpDF op = 1))).length = (ops.map s5OpDF).count 1 := fun ops => by
    induction ops with | nil => rfl | cons x tl ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]; by_cases h1 : s5OpDF x = 1 <;> simp [h1, ih]
  have hci_df : ∀ i, (ci i).dF = (O i).sum := fun i => by rw [S5Item.dF, hOps_df, (hci_p i).2]
  have hci_u1 : ∀ i, (ci i).u1 = (O i).count 1 := fun i => by rw [S5Item.u1, s5ItemU1, hOps_u1, (hci_p i).2]
  have hci_o2 : ∀ i, s5ItemO (ci i) = ((O i).filter (2 ≤ ·)).sum := fun i => by
    have aux : ∀ ops : List S5Op, ((ops.filter (fun op => decide (2 ≤ s5OpDF op))).map s5OpDF).sum =
        ((ops.map s5OpDF).filter (fun x => decide (2 ≤ x))).sum := fun ops => by
      rw [List.filter_map]; rfl
    rw [s5ItemO, aux, (hci_p i).2]
  have hbf_df : s5ItemsDF bf = ∑ i : Fin (n + 3), a i := by
    rw [s5ItemsDF, ← fin_sum_eq_list_map_sum bi S5Item.dF]; exact Finset.sum_congr rfl (fun i _ => hbi_df i)
  have hcf_df : s5ItemsDF cf = ∑ i : Fin (n + 3), (O i).sum := by
    rw [s5ItemsDF, ← fin_sum_eq_list_map_sum ci S5Item.dF]; exact Finset.sum_congr rfl (fun i _ => hci_df i)
  have hcf_u1 : s5ItemsU1 cf = ∑ i : Fin (n + 3), (O i).count 1 := by
    rw [s5ItemsU1, ← fin_sum_eq_list_map_sum ci S5Item.u1]; exact Finset.sum_congr rfl (fun i _ => hci_u1 i)
  have hbf_all : ∀ it ∈ bf, it.valid true := fun it hit => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨(hBCO i).1, hrep_v (a i)⟩
  have hcf_all : ∀ it ∈ cf, it.valid false := fun it hit => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact ⟨(hBCO i).2.1, (hci_p i).1⟩
  have hbf_op1 : ∀ it ∈ bf, ∀ op ∈ it.ops, s5OpDF op = 1 := fun it hit op hop => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
    rw [List.mem_replicate.mp hop |>.2]; rfl
  have hcf_ops : ∀ it ∈ cf, ∀ op ∈ it.ops, 1 ≤ s5OpDF op ∧ s5OpDF op ≤ Dm := fun it hit op hop => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
    have hm : s5OpDF op ∈ O i := by rw [← (hci_p i).2]; exact List.mem_map_of_mem hop
    exact (hBCO i).2.2 _ hm
  have hbflex : List.Pairwise s5LexItems bf := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [bf, List.getElem_ofFn, s5LexItems, hbi_df]
    exact (hlex ⟨i, by clear * - hi hbfl; omega⟩ ⟨j, by clear * - hj hbfl; omega⟩ hij).1
  have hcflex : List.Pairwise s5LexItems cf := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [cf, List.getElem_ofFn, s5LexItems, hci_df]
    exact (hlex ⟨i, by clear * - hi hcfl; omega⟩ ⟨j, by clear * - hj hcfl; omega⟩ hij).2
  have hbf0 : 3 ≤ (bf[0]'(s5_lt0 hbfl hM3)).deg := by simpa [bf, bi] using hB0
  have hcf0 : 3 ≤ (cf[0]'(s5_lt0 hcfl hM3)).deg := by simpa [cf, ci] using hC0
  have hbf_d2 : ∀ z ∈ bf, z.deg = 2 → z.dF = 0 ∨ ∃ w ∈ bf.erase z, z.dF ≤ w.dF + 1 := fun z hz hz2 => by
    rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
    rcases hB2 i hz2 with h0 | ⟨j, hji, hle⟩
    · exact Or.inl (by rw [hbi_df, h0])
    · right
      by_cases heq : bi j = bi i
      · have hcnt2 : 2 ≤ bf.count (bi i) := by
          rw [list_count_eq_card_fin_filter bf hbfl (bi i)]
          have hsub : ({i, j} : Finset (Fin (n + 3))) ⊆ univ.filter (fun k : Fin (n + 3) => bf[k.val]'(hbfl.symm ▸ k.isLt) = bi i) := fun k hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, bf, List.getElem_ofFn]
            rcases hk with rfl | rfl; rfl; exact heq
          have := Finset.card_le_card hsub; rw [Finset.card_pair hji.symm] at this; exact this
        have hmem_e : bi i ∈ bf.erase (bi i) := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
        exact ⟨bi i, hmem_e, by rw [hbi_df]; omega⟩
      · exact ⟨bi j, (List.mem_erase_of_ne heq).mpr (List.mem_ofFn.mpr ⟨j, rfl⟩), by rw [hbi_df, hbi_df]; exact hle⟩
  have hbf_gap' : ∀ it ∈ bf, 3 ≤ it.deg → (bf[0]'(s5_lt0 hbfl hM3)).dF < it.dF →
      (bf[0]'(s5_lt0 hbfl hM3)).deg ≤ it.deg + (cf[(n + 3) - 1]'(s5g_lt_pred hcfl hM3)).deg := fun it hit h3 hlt => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
    simp only [bf, cf, List.getElem_ofFn, hbi_df] at hlt ⊢
    exact hBgap i h3 hlt
  have hcf_gap' : ∀ it ∈ cf, 3 ≤ it.deg → ((cf[0]'(s5_lt0 hcfl hM3)).dF + Dm < it.dF ∨
      (¬ (Dm - 2 ≤ (bf[0]'(s5_lt0 hbfl hM3)).dF) ∧ (cf[0]'(s5_lt0 hcfl hM3)).dF < it.dF)) →
      (cf[0]'(s5_lt0 hcfl hM3)).deg ≤ it.deg + (bf[(n + 3) - 1]'(s5g_lt_pred hbfl hM3)).deg := fun it hit h3 hor => by
    rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩
    simp only [bf, cf, List.getElem_ofFn, hbi_df, hci_df] at hor ⊢
    exact hCgap i h3 hor
  have hCap0' : 2 * (Dm - 1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf ∧
      ∀ it_b ∈ bf, ∀ it_c ∈ cf, Dm + (it_b.dF + it_c.u1) ≤ b₁ + c₁ + s5ItemsDF bf + s5ItemsU1 cf := by
    rw [hbf_df, hcf_u1]
    refine ⟨hCap1, fun it_b hb it_c hc => ?_⟩
    rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩; rcases List.mem_ofFn.mp hc with ⟨j, rfl⟩
    rw [hbi_df, hci_u1]; have := hCap2 i j; clear * - this; omega
  have hcf_d2_top' : ∀ z ∈ cf, z.deg = 2 → z.dF ≤ (cf[0]'(s5_lt0 hcfl hM3)).dF + Dm ∨
      (∃ w ∈ cf, 3 ≤ w.deg ∧ z.dF ≤ w.dF) ∨
      (s5ItemO z = 0 ∧ 2 * z.dF + Dm ≤ s5ItemsDF cf + 1) := fun z hz h2 => by
    rcases List.mem_ofFn.mp hz with ⟨i, rfl⟩
    simp only [cf, List.getElem_ofFn, hci_df, hci_o2, hcf_df]
    rcases hC2 i h2 with h1 | ⟨j, hj3, hjle⟩ | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨ci j, List.mem_ofFn.mpr ⟨j, rfl⟩, hj3, by rw [hci_df]; exact hjle⟩)
    · exact Or.inr (Or.inr h3)
  have hcf_dom_ex' : ∀ it ∈ cf, (∃ w ∈ cf, 3 ≤ w.deg ∧ it.dF ≤ w.dF + Dm) ∨
      (it.deg = 2 ∧ s5ItemO it = 0 ∧ 2 * it.dF + Dm ≤ s5ItemsDF cf + 1) := fun it hit => by
    by_cases h3 : 3 ≤ it.deg
    · exact Or.inl ⟨it, hit, h3, by omega⟩
    · have h2 : it.deg = 2 := by have := (hcf_all it hit).1; omega
      rcases hcf_d2_top' it hit h2 with h1 | ⟨w, hw, hw3, hwle⟩ | h3'
      · exact Or.inl ⟨cf[0]'(s5_lt0 hcfl hM3), List.getElem_mem _, hcf0, h1⟩
      · exact Or.inl ⟨w, hw, hw3, by omega⟩
      · exact Or.inr ⟨h2, h3'⟩
  have hsb : (bf.map S5Item.deg).sum = ∑ i : Fin (n + 3), B i := by
    rw [← fin_sum_eq_list_map_sum bi S5Item.deg]
  have hsc : (cf.map S5Item.deg).sum = ∑ i : Fin (n + 3), C i := by
    rw [← fin_sum_eq_list_map_sum ci S5Item.deg]
  have hdc : s5DcapAll bf cf = (∑ i : Fin (n + 3), min (B i - 2) (C i - 2)) - 1 := by
    have h1 := s5DcapAll_add_one_eq bf cf (by clear * - hM3; omega) hbfl hcfl hbf0 hcf0
    have h2 : (((bf.map (fun it => it.deg - 2)).zip (cf.map (fun it => it.deg - 2))).map (fun p => min p.1 p.2)).sum =
        ∑ i : Fin (n + 3), min (B i - 2) (C i - 2) := by
      rw [← List.sum_ofFn]; congr 1
      apply List.ext_getElem (by simp [hbfl, hcfl]); intro i hi _
      simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, bf, cf, bi, ci]
    rw [h2] at h1; clear * - h1; omega
  have hsrb : sr + 3 ≤ (n + 3) + b₁ := by clear * - hubb; omega
  have hna3' : ¬((∀ it ∈ bf, it.deg = 3) ∧ (∀ it ∈ cf, it.deg = 3) ∧ sr = (n + 3) - 2 ∧ b₁ = 1 ∧ c₁ = 1) := by
    rintro ⟨hb3, hc3, hsr', hb1', hc1'⟩
    exact hna3 ⟨hsr', hb1', hc1', fun i => ⟨hb3 (bi i) (List.mem_ofFn.mpr ⟨i, rfl⟩), hc3 (ci i) (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩⟩
  have hcert : S5Dmge3Cert (p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf) (p) (q) (t) (sr) (b₁) (c₁) (bf : Multiset S5Item) (cf : Multiset S5Item) := by
    rcases hhub with (h0 | ⟨w, hw3, hwa, hw4 | ⟨hall3, hbc3⟩⟩) | ⟨w, hw3, hw1 | ⟨hw2, hcnt | ⟨hc4, hc3⟩⟩⟩ | ⟨⟨i0, hi0⟩, hall_o3, honc | ⟨x, y, hxy, hyu, hxg⟩⟩
    · exact s5_F3A_terminal_Dmge3_on_c (d := p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
        hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0
        hbf_op1 hcf_ops hbf_d2 hbf_gap' hcf_gap' (Or.inl (by simpa [bf, hbi_df] using h0))
        hCap0' (by rw [hbf_df, hcf_df]; exact hCapdf) (by rw [hcf_df]; exact hDmex) hcf_dom_ex' hcf_d2_top'
        (by rw [hsb]; exact hs1) (by rw [hsb, hsc]; exact hs2) (by rw [hbf_df, hcf_df]; exact hsumf)
        hsrc hsrb (by rw [hbf_df]; exact hubb) hna3' (by rw [hdc]; exact hsr) rfl
    · exact s5_F3A_terminal_Dmge3_bswap (d := p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
        hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0
        hbf_op1 hcf_ops hbf_d2 hbf_gap' hcf_gap'
        (Or.inr (Or.inl ⟨bi w, List.mem_ofFn.mpr ⟨w, rfl⟩, Or.inr (Or.inl ⟨hw4, by rw [hbi_df]; exact hwa⟩)⟩))
        hCap0' (by rw [hbf_df, hcf_df]; exact hCapdf) (by rw [hcf_df]; exact hDmex) hcf_dom_ex' hcf_d2_top'
        (by rw [hsb]; exact hs1) (by rw [hsb, hsc]; exact hs2) (by rw [hbf_df, hcf_df]; exact hsumf)
        hsrc hsrb (by rw [hbf_df]; exact hubb) hna3' (by rw [hdc]; exact hsr) rfl
    · exact s5_F3A_terminal_Dmge3_bswap (d := p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
        hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0
        hbf_op1 hcf_ops hbf_d2 hbf_gap' hcf_gap'
        (Or.inr (Or.inl ⟨bi w, List.mem_ofFn.mpr ⟨w, rfl⟩, Or.inr (Or.inr ⟨hw3, by rw [hbi_df]; exact hwa,
          Or.inr (Or.inr ⟨fun it hit => by rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact hall3 i, hbc3⟩)⟩)⟩))
        hCap0' (by rw [hbf_df, hcf_df]; exact hCapdf) (by rw [hcf_df]; exact hDmex) hcf_dom_ex' hcf_d2_top'
        (by rw [hsb]; exact hs1) (by rw [hsb, hsc]; exact hs2) (by rw [hbf_df, hcf_df]; exact hsumf)
        hsrc hsrb (by rw [hbf_df]; exact hubb) hna3' (by rw [hdc]; exact hsr) rfl
    · exact s5_F3A_terminal_Dmge3_bswap (d := p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
        hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0
        hbf_op1 hcf_ops hbf_d2 hbf_gap' hcf_gap'
        (Or.inr (Or.inl ⟨bi w, List.mem_ofFn.mpr ⟨w, rfl⟩, Or.inl ⟨hw3, by rw [hbi_df]; exact hw1⟩⟩))
        hCap0' (by rw [hbf_df, hcf_df]; exact hCapdf) (by rw [hcf_df]; exact hDmex) hcf_dom_ex' hcf_d2_top'
        (by rw [hsb]; exact hs1) (by rw [hsb, hsc]; exact hs2) (by rw [hbf_df, hcf_df]; exact hsumf)
        hsrc hsrb (by rw [hbf_df]; exact hubb) hna3' (by rw [hdc]; exact hsr) rfl
    · refine s5_F3A_terminal_Dmge3_bswap (d := p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
        hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0
        hbf_op1 hcf_ops hbf_d2 hbf_gap' hcf_gap'
        (Or.inr (Or.inl ⟨bi w, List.mem_ofFn.mpr ⟨w, rfl⟩, Or.inr (Or.inr ⟨hw3, by rw [hbi_df]; exact hw2, Or.inl ?_⟩)⟩))
        hCap0' (by rw [hbf_df, hcf_df]; exact hCapdf) (by rw [hcf_df]; exact hDmex) hcf_dom_ex' hcf_d2_top'
        (by rw [hsb]; exact hs1) (by rw [hsb, hsc]; exact hs2) (by rw [hbf_df, hcf_df]; exact hsumf)
        hsrc hsrb (by rw [hbf_df]; exact hubb) hna3' (by rw [hdc]; exact hsr) rfl
      have hcard_eq := card_fin_filter_eq_list_filter_length bf hbfl (fun z => decide (1 ≤ z.dF))
      rw [← hcard_eq]
      have hbf_get : ∀ i : Fin (n + 3), (bf[i.val]'(hbfl.symm ▸ i.isLt)).dF = a i := fun i => by
        simp only [bf, List.getElem_ofFn, Fin.eta, hbi_df]
      simpa only [decide_eq_true_eq, hbf_get] using hcnt
    · exact s5_F3A_terminal_Dmge3_bswap (d := p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
        hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0
        hbf_op1 hcf_ops hbf_d2 hbf_gap' hcf_gap'
        (Or.inr (Or.inl ⟨bi w, List.mem_ofFn.mpr ⟨w, rfl⟩, Or.inr (Or.inr ⟨hw3, by rw [hbi_df]; exact hw2,
          Or.inr (Or.inl ⟨by simpa [cf, ci] using hc4, fun it hit h3 => by
            rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; simp only [cf, List.getElem_ofFn, hci_df]; exact hc3 i h3⟩)⟩)⟩))
        hCap0' (by rw [hbf_df, hcf_df]; exact hCapdf) (by rw [hcf_df]; exact hDmex) hcf_dom_ex' hcf_d2_top'
        (by rw [hsb]; exact hs1) (by rw [hsb, hsc]; exact hs2) (by rw [hbf_df, hcf_df]; exact hsumf)
        hsrc hsrb (by rw [hbf_df]; exact hubb) hna3' (by rw [hdc]; exact hsr) rfl
    · exact s5_F3A_terminal_Dmge3_on_c (d := p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
        hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0
        hbf_op1 hcf_ops hbf_d2 hbf_gap' hcf_gap'
        (Or.inr ⟨⟨ci i0, List.mem_ofFn.mpr ⟨i0, rfl⟩, by rw [hci_o2]; exact hi0⟩, fun it hit hpos => by
          rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; rw [hci_o2] at hpos
          exact ⟨hall_o3 i hpos, by simp only [bf, List.getElem_ofFn, hbi_df, hci_u1]; exact honc i hpos⟩⟩)
        hCap0' (by rw [hbf_df, hcf_df]; exact hCapdf) (by rw [hcf_df]; exact hDmex) hcf_dom_ex' hcf_d2_top'
        (by rw [hsb]; exact hs1) (by rw [hsb, hsc]; exact hs2) (by rw [hbf_df, hcf_df]; exact hsumf)
        hsrc hsrb (by rw [hbf_df]; exact hubb) hna3' (by rw [hdc]; exact hsr) rfl
    · refine s5_F3A_terminal_Dmge3_bswap (d := p + q + t + sr + s5ItemsDS bf + s5ItemsDS cf)
        hM3 hp2 hpq hq3 hqt hb1 hc1 hDm3 bf cf hbfl hcfl hbflex hcflex hbf_all hcf_all hbf0 hcf0
        hbf_op1 hcf_ops hbf_d2 hbf_gap' hcf_gap'
        (Or.inr (Or.inr ⟨x, y, hxy,
          fun it hit => by rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; rw [hci_u1]; exact hyu i,
          fun it hit hpos => by rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; rw [hci_o2] at hpos; exact hall_o3 i hpos,
          ⟨ci i0, List.mem_ofFn.mpr ⟨i0, rfl⟩, by rw [hci_o2]; exact hi0⟩, ?_⟩))
        hCap0' (by rw [hbf_df, hcf_df]; exact hCapdf) (by rw [hcf_df]; exact hDmex) hcf_dom_ex' hcf_d2_top'
        (by rw [hsb]; exact hs1) (by rw [hsb, hsc]; exact hs2) (by rw [hbf_df, hcf_df]; exact hsumf)
        hsrc hsrb (by rw [hbf_df]; exact hubb) hna3' (by rw [hdc]; exact hsr) rfl
      rcases hxg with h0 | ⟨w, hw3, hwx, hw4 | ⟨hall3, hbc3⟩⟩
      · exact Or.inl (by simpa [bf, hbi_df] using h0)
      · exact Or.inr ⟨bi w, List.mem_ofFn.mpr ⟨w, rfl⟩, hw3, by rw [hbi_df]; exact hwx, Or.inl hw4⟩
      · exact Or.inr ⟨bi w, List.mem_ofFn.mpr ⟨w, rfl⟩, hw3, by rw [hbi_df]; exact hwx,
          Or.inr ⟨fun it hit => by rcases List.mem_ofFn.mp hit with ⟨i, rfl⟩; exact hall3 i, hbc3⟩⟩
  rcases hcert n bf cf hbfl hcfl rfl rfl ⟨hMt1, hMpq⟩ hbf_op1 with
    ⟨π, σ, d0, eb, ec, gb, gc, m, jb, jc, r, hb, hc, P, Q, T, hQT, hd0, hj, hsr_e, hkb, hkc, hB0', hC0', hI, hm, hK0, hK1, hK2, hW⟩
  have hbf_df_get : ∀ i : Fin (n + 3), (bf[i.val]'(hbfl.symm ▸ i.isLt)).dF = a i := fun i => by
    simp only [bf, List.getElem_ofFn, Fin.eta, hbi_df]
  have hbf_deg_get : ∀ i : Fin (n + 3), (bf[i.val]'(hbfl.symm ▸ i.isLt)).deg = B i := fun i => by
    simp only [bf, List.getElem_ofFn, Fin.eta, bi]
  have hcf_deg_get : ∀ i : Fin (n + 3), (cf[i.val]'(hcfl.symm ▸ i.isLt)).deg = C i := fun i => by
    simp only [cf, List.getElem_ofFn, Fin.eta, ci]
  have hcf_ops_get : ∀ i : Fin (n + 3), (cf[i.val]'(hcfl.symm ▸ i.isLt)).ops.map s5OpDF = O i := fun i => by
    simp only [cf, List.getElem_ofFn, Fin.eta, (hci_p i).2]
  refine ⟨π, σ, d0, eb, ec, gb, gc, m, jb, jc, r, hb, hc, P, Q, T,
    fun i => ⟨by simpa only [hbf_df_get] using (hQT i).1, by simpa only [hcf_ops_get] using (hQT i).2⟩,
    hd0, hj, hsr_e, hkb, hkc, by simpa only [hbf_deg_get] using hB0', by simpa only [hcf_deg_get] using hC0',
    fun x => ⟨by simpa only [hbf_deg_get] using (hI x).1, by simpa only [hcf_deg_get] using (hI x).2.1, (hI x).2.2.1, (hI x).2.2.2⟩,
    hm, hK0, hK1, hK2, hW⟩

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3.main_proof
