import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2
-- Credit: @Zauberio

/-!
# Decision Positive 1-in-3-SAT to Signed-Unary NAE-3-SAT (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2`)

Reduces `ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2` (`¬ IsPolyTime LN` for signed-unary NAE-3-SAT) to Decision Positive 1-in-3-SAT
(`H1`), via Schaefer's 4-clause anchor encoding into signed-unary bitstrings, exact parser
round-trip, and polynomial-time composition closure (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R3

open ComplexityTheory

private def unary_p : List Bool → Option (ℕ × List Bool) :=
  List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))

private def lit_p : List Bool → Option ((Bool × ℕ) × List Bool)
  | [] => none
  | p :: r => (unary_p r).map (fun a => ((p, a.1), a.2))

private def clause_p : List Bool → Option (((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ)) × List Bool) := fun s => do
  let (a, r) ← lit_p s; let (b, r) ← lit_p r; let (c, r) ← lit_p r; some ((a, b, c), r)

private def formula_p : ℕ → List Bool → Option (List ((Bool × ℕ) × (Bool × ℕ) × (Bool × ℕ))) :=
  Nat.rec (fun s => if s.isEmpty then some [] else none)
    (fun _ prev s => if s.isEmpty then some [] else do
      let (c, r) ← clause_p s; let cs ← prev r; some (c :: cs))

private def encLit (p : Bool) (u : List Bool) : List Bool :=
  p :: (u.map (fun _ => true) ++ [false])

private def encCl (c : (Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) : List Bool :=
  encLit c.1.1 c.1.2 ++ encLit c.2.1.1 c.2.1.2 ++ encLit c.2.2.1 c.2.2.2

private def encFrm (cs : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool))) : List Bool :=
  (cs.map encCl).flatten

private lemma unary_p_ones (u r : List Bool) :
    unary_p (u.map (fun _ => true) ++ false :: r) = some (u.length, r) := by
  induction u with
  | nil => rfl
  | cons _ t ih =>
    change (unary_p (t.map (fun _ => true) ++ false :: r)).map (fun p => (p.1 + 1, p.2)) = _
    rw [ih]; rfl

private lemma lit_p_encLit (p : Bool) (u r : List Bool) :
    lit_p (encLit p u ++ r) = some ((p, u.length), r) := by
  change (unary_p ((u.map (fun _ => true) ++ [false]) ++ r)).map (fun a => ((p, a.1), a.2)) = _
  rw [List.append_assoc, List.singleton_append, unary_p_ones]
  rfl

private lemma clause_p_encCl (c : (Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) (r : List Bool) :
    clause_p (encCl c ++ r) = some (((c.1.1, c.1.2.length), (c.2.1.1, c.2.1.2.length), (c.2.2.1, c.2.2.2.length)), r) := by
  unfold clause_p encCl
  rw [List.append_assoc, List.append_assoc, lit_p_encLit]
  change (lit_p (encLit c.2.1.1 c.2.1.2 ++ (encLit c.2.2.1 c.2.2.2 ++ r))).bind
    (fun p => (lit_p p.2).bind fun q => some (((c.1.1, c.1.2.length), p.1, q.1), q.2)) = _
  rw [lit_p_encLit]
  change (lit_p (encLit c.2.2.1 c.2.2.2 ++ r)).bind
    (fun q => some (((c.1.1, c.1.2.length), (c.2.1.1, c.2.1.2.length), q.1), q.2)) = _
  rw [lit_p_encLit]
  rfl

private lemma encCl_length (c : (Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) :
    (encCl c).length = c.1.2.length + c.2.1.2.length + c.2.2.2.length + 6 := by
  simp [encCl, encLit]; omega

private lemma encFrm_length_ge (cs : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool))) :
    cs.length ≤ (encFrm cs).length := by
  induction cs with
  | nil => simp [encFrm]
  | cons c t ih =>
    have hc := encCl_length c
    simp only [encFrm, List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at ih ⊢
    omega

private lemma encFrm_mem_lt (cs : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)))
    {c} (hc : c ∈ cs) :
    c.1.2.length < (encFrm cs).length + 1 ∧
    c.2.1.2.length < (encFrm cs).length + 1 ∧
    c.2.2.2.length < (encFrm cs).length + 1 := by
  induction cs with
  | nil => cases hc
  | cons c0 t ih =>
    simp only [encFrm, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
    rcases List.mem_cons.mp hc with rfl | ht
    · have hl := encCl_length c
      omega
    · obtain ⟨h1, h2, h3⟩ := ih ht
      omega

private lemma formula_p_encFrm (cs : List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool))) :
    ∀ n, cs.length ≤ n →
      formula_p n (encFrm cs) =
        some (cs.map fun c => ((c.1.1, c.1.2.length), (c.2.1.1, c.2.1.2.length), (c.2.2.1, c.2.2.2.length))) := by
  induction cs with
  | nil =>
    intro n _
    cases n <;> rfl
  | cons c t ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      have hne : (encFrm (c :: t)).isEmpty = false := by
        have hpos : 0 < (encFrm (c :: t)).length := by
          have := encCl_length c
          simp only [encFrm, List.map_cons, List.flatten_cons, List.length_append]
          omega
        cases h : encFrm (c :: t) with
        | nil => simp [h] at hpos
        | cons _ _ => rfl
      change (if (encFrm (c :: t)).isEmpty then some [] else
        (clause_p (encFrm (c :: t))).bind fun p => (formula_p n p.2).bind fun cs => some (p.1 :: cs)) = _
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hcons : encFrm (c :: t) = encCl c ++ encFrm t := rfl
      rw [hcons, clause_p_encCl]
      simp only [Option.bind_some]
      rw [ih n (by simpa using hn)]
      rfl

private lemma pad_getD (w : List Bool) (N k : ℕ) (hk : k < N) :
    (w.take N ++ List.replicate (N - w.length) false)[k]?.getD false = w[k]?.getD false := by
  by_cases hkw : k < w.length
  · have hlt : k < (w.take N).length := by simp; omega
    rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt hk]
  · have hle : (w.take N).length ≤ k := by simp; omega
    have hlt2 : k - (w.take N).length < N - w.length := by simp; omega
    rw [List.getElem?_append_right hle]
    have hrepl : (List.replicate (N - w.length) false)[k - (w.take N).length]? = some false :=
      List.getElem?_replicate_of_lt hlt2
    rw [hrepl, List.getElem?_eq_none (by omega)]
    rfl


private lemma four_nae_iff_1in3 (b1 b2 b3 : Bool) :
    ((b1 || b2 || b3) = true ∧ (!b1 || !b2 || !b3) = true) ∧
    ((!b1 || !b2) = true) ∧ ((!b1 || !b3) = true) ∧ ((!b2 || !b3) = true) ↔
    ((b1 = true ∧ b2 = false ∧ b3 = false) ∨
     (b1 = false ∧ b2 = true ∧ b3 = false) ∨
     (b1 = false ∧ b2 = false ∧ b3 = true)) := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- Decision Positive 1-in-3-SAT is not in P. -/
def H1 : Prop :=
  let L1in3 := fun (F : List (List Bool × List Bool × List Bool)) =>
    @decide (∃ a : List Bool, ∀ c ∈ F,
      let b1 := a[c.1.length]?.getD false
      let b2 := a[c.2.1.length]?.getD false
      let b3 := a[c.2.2.length]?.getD false
      (b1 = true ∧ b2 = false ∧ b3 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true)) (Classical.propDecidable _)
  ¬ IsPolyTime L1in3

/-- Polynomial-time closure of composing a `LN` decider with Schaefer's 4-clause 1-in-3 encoding. -/
def H2 : Prop :=
  ∀ LN : List Bool → Bool, IsPolyTime LN →
    IsPolyTime (fun F : List (List Bool × List Bool × List Bool) =>
      LN ((F.map fun c =>
        let l1 := true :: (true :: c.1.map (fun _ => true) ++ [false])
        let l2 := true :: (true :: c.2.1.map (fun _ => true) ++ [false])
        let l3 := true :: (true :: c.2.2.map (fun _ => true) ++ [false])
        let l0 := [false, false]
        (l1 ++ l2 ++ l3) ++ (l1 ++ l2 ++ l0) ++ (l1 ++ l3 ++ l0) ++ (l2 ++ l3 ++ l0)).flatten))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1.H2 := by
  intro h1in3 hComp hLN
  apply h1in3
  let Lit := Bool × ℕ
  let Clause := Lit × Lit × Lit
  let unary : List Bool → Option (ℕ × List Bool) :=
    List.rec none (fun b r m => bif b then m.map (fun p => (p.1 + 1, p.2)) else some (0, r))
  let lit : List Bool → Option (Lit × List Bool)
    | [] => none
    | p :: r => (unary r).map (fun a => ((p, a.1), a.2))
  let clause : List Bool → Option (Clause × List Bool) := fun s => do
    let (a, r) ← lit s; let (b, r) ← lit r; let (c, r) ← lit r; some ((a, b, c), r)
  let formula : ℕ → List Bool → Option (List Clause) :=
    Nat.rec (fun s => if s.isEmpty then some [] else none)
      (fun _ prev s => if s.isEmpty then some [] else do
        let (c, r) ← clause s; let cs ← prev r; some (c :: cs))
  let bnd := fun (n : ℕ) (cs : List Clause) =>
    cs.all (fun c => decide (c.1.2 < n) && decide (c.2.1.2 < n) && decide (c.2.2.2 < n))
  let RN := fun (p : List Bool × List Bool) =>
    decide (p.2.length = p.1.length + 1) &&
      match formula p.1.length p.1 with
      | none => false
      | some cs =>
        let v := fun (l : Lit) => p.2[l.2]?.getD false == l.1
        bnd (p.1.length + 1) cs &&
          cs.all (fun c => (v c.1 || v c.2.1 || v c.2.2) && (!(v c.1) || !(v c.2.1) || !(v c.2.2)))
  let LN := fun (x : List Bool) =>
    @decide (∃ w : List Bool, w.length = x.length + 1 ∧ RN (x, w) = true) (Classical.propDecidable _)
  have hlit_eq : ∀ s, lit s = lit_p s := fun s => by cases s <;> rfl
  have hcl_eq : ∀ s, clause s = clause_p s := fun s => by
    change (lit s).bind (fun p => (lit p.2).bind fun q => (lit q.2).bind fun t => some ((p.1, q.1, t.1), t.2)) =
      (lit_p s).bind (fun p => (lit_p p.2).bind fun q => (lit_p q.2).bind fun t => some ((p.1, q.1, t.1), t.2))
    simp_rw [hlit_eq]; rfl
  have hfrm_eq : ∀ n s, formula n s = formula_p n s := by
    intro n; induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      change (if s.isEmpty then some [] else (clause s).bind fun p => (formula n p.2).bind fun cs => some (p.1 :: cs)) =
        (if s.isEmpty then some [] else (clause_p s).bind fun p => (formula_p n p.2).bind fun cs => some (p.1 :: cs))
      simp_rw [hcl_eq, ih]; rfl
  let enc1in3 : List (List Bool × List Bool × List Bool) → List Bool := fun F =>
    (F.map fun c =>
      let l1 := true :: (true :: c.1.map (fun _ => true) ++ [false])
      let l2 := true :: (true :: c.2.1.map (fun _ => true) ++ [false])
      let l3 := true :: (true :: c.2.2.map (fun _ => true) ++ [false])
      let l0 := [false, false]
      (l1 ++ l2 ++ l3) ++ (l1 ++ l2 ++ l0) ++ (l1 ++ l3 ++ l0) ++ (l2 ++ l3 ++ l0)).flatten
  have hEncPoly : IsPolyTime (fun F => LN (enc1in3 F)) := hComp LN hLN
  let expand : List (List Bool × List Bool × List Bool) →
      List ((Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool)) := fun F =>
    (F.map fun c =>
      [((true, false :: c.1), (true, false :: c.2.1), (true, false :: c.2.2)),
       ((true, false :: c.1), (true, false :: c.2.1), (false, [])),
       ((true, false :: c.1), (true, false :: c.2.2), (false, [])),
       ((true, false :: c.2.1), (true, false :: c.2.2), (false, []))]).flatten
  have hMapEq : ∀ F : List (List Bool × List Bool × List Bool),
      encFrm (expand F) = enc1in3 F := by
    intro F
    induction F with
    | nil => rfl
    | cons c t ih =>
      have hstep : encFrm (expand (c :: t)) =
          (let l1 := true :: (true :: c.1.map (fun _ => true) ++ [false])
           let l2 := true :: (true :: c.2.1.map (fun _ => true) ++ [false])
           let l3 := true :: (true :: c.2.2.map (fun _ => true) ++ [false])
           let l0 := [false, false]
           (l1 ++ l2 ++ l3) ++ (l1 ++ l2 ++ l0) ++ (l1 ++ l3 ++ l0) ++ (l2 ++ l3 ++ l0)) ++
          encFrm (expand t) := by
        simp [expand, encFrm, encCl, encLit, List.append_assoc]
      rw [hstep, ih]
      simp [enc1in3, List.append_assoc]
  convert hEncPoly using 1
  funext F
  change @decide (∃ a : List Bool, ∀ c ∈ F,
      let b1 := a[c.1.length]?.getD false
      let b2 := a[c.2.1.length]?.getD false
      let b3 := a[c.2.2.length]?.getD false
      (b1 = true ∧ b2 = false ∧ b3 = false) ∨
      (b1 = false ∧ b2 = true ∧ b3 = false) ∨
      (b1 = false ∧ b2 = false ∧ b3 = true)) (Classical.propDecidable _) = LN (enc1in3 F)
  rw [← hMapEq F]
  dsimp only [LN, RN, bnd]
  set cs0 := expand F
  set x := encFrm cs0
  have hFrm : formula x.length x =
      some (cs0.map fun c => ((c.1.1, c.1.2.length), (c.2.1.1, c.2.1.2.length), (c.2.2.1, c.2.2.2.length))) :=
    (hfrm_eq x.length x).trans (formula_p_encFrm cs0 x.length (encFrm_length_ge cs0))
  have hBnd : (cs0.map fun c => ((c.1.1, c.1.2.length), (c.2.1.1, c.2.1.2.length), (c.2.2.1, c.2.2.2.length))).all
      (fun c => decide (c.1.2 < x.length + 1) && decide (c.2.1.2 < x.length + 1) && decide (c.2.2.2 < x.length + 1)) = true := by
    rw [List.all_eq_true]
    intro c hc
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    obtain ⟨h1, h2, h3⟩ := encFrm_mem_lt cs0 hc0
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h1, h2⟩, h3⟩
  apply congrArg (fun P => @decide P (Classical.propDecidable _))
  apply propext
  constructor
  · rintro ⟨a, ha⟩
    let w0 := false :: a
    let w := w0.take (x.length + 1) ++ List.replicate (x.length + 1 - w0.length) false
    refine ⟨w, by simp [w]; omega, ?_⟩
    rw [hFrm]; dsimp only; rw [hBnd]
    simp only [show w.length = x.length + 1 by simp [w]; omega,
      decide_true, Bool.true_and, List.all_eq_true]
    intro c hc
    rcases List.mem_map.mp hc with ⟨c1, hc1, rfl⟩
    obtain ⟨hl1, hl2, hl3⟩ := encFrm_mem_lt cs0 hc1
    rcases List.mem_flatten.mp hc1 with ⟨ls, hls, hc1_in⟩
    rcases List.mem_map.mp hls with ⟨c0, hc0, rfl⟩
    obtain ⟨⟨h1a, h1b⟩, h12, h13, h23⟩ := (four_nae_iff_1in3 _ _ _).mpr (ha c0 hc0)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1_in
    rcases hc1_in with rfl | rfl | rfl | rfl
    · dsimp only
      rw [pad_getD w0 _ _ hl1, pad_getD w0 _ _ hl2, pad_getD w0 _ _ hl3]
      simp [w0, beq_true, h1a, h1b]
    · dsimp only
      rw [pad_getD w0 _ _ hl1, pad_getD w0 _ _ hl2, pad_getD w0 _ _ hl3]
      simp [w0, beq_true, h12]
    · dsimp only
      rw [pad_getD w0 _ _ hl1, pad_getD w0 _ _ hl2, pad_getD w0 _ _ hl3]
      simp [w0, beq_true, h13]
    · dsimp only
      rw [pad_getD w0 _ _ hl1, pad_getD w0 _ _ hl2, pad_getD w0 _ _ hl3]
      simp [w0, beq_true, h23]
  · rintro ⟨w, hlen, hrn⟩
    rw [hFrm] at hrn; dsimp only at hrn; rw [hBnd] at hrn
    simp only [hlen, decide_true, Bool.true_and, List.all_eq_true] at hrn
    let w' := if w.headD false then w.map (!·) else w
    have hw'_len : w'.length = x.length + 1 := by
      dsimp only [w']; split_ifs <;> simp [hlen]
    have hw'_head : w'.headD false = false := by
      dsimp only [w']
      by_cases hh : w.headD false = true
      · simp only [hh, ↓reduceIte]
        cases hw_eq : w with
        | nil => simp [hw_eq] at hh
        | cons b tl => simp [hw_eq] at hh; subst hh; rfl
      · simp only [hh, ↓reduceIte]; exact Bool.eq_false_iff.mpr hh
    have hw'_sat : ∀ c1 ∈ cs0,
        let v1 := w'[c1.1.2.length]?.getD false == c1.1.1
        let v2 := w'[c1.2.1.2.length]?.getD false == c1.2.1.1
        let v3 := w'[c1.2.2.2.length]?.getD false == c1.2.2.1
        (v1 || v2 || v3) = true ∧ (!v1 || !v2 || !v3) = true := by
      intro c1 hc1
      have hmc := hrn _ (List.mem_map.mpr ⟨c1, hc1, rfl⟩)
      simp only [Bool.and_eq_true] at hmc
      dsimp only [w']
      by_cases hh : w.headD false = true
      · simp only [hh, ↓reduceIte]
        obtain ⟨hl1, hl2, hl3⟩ := encFrm_mem_lt cs0 hc1
        have hwlen : w.length = (encFrm cs0).length + 1 := hlen
        have hget : ∀ k < w.length, (w.map (!·))[k]?.getD false = !(w[k]?.getD false) := by
          intro k hk
          simp [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by simpa using hk : k < (w.map (!·)).length)]
        have hbeq : ∀ a b : Bool, ((!a) == b) = !(a == b) := by decide
        rw [hget _ (by omega), hget _ (by omega), hget _ (by omega), hbeq, hbeq, hbeq]
        simp only [Bool.not_not]
        exact ⟨hmc.2, hmc.1⟩
      · simp only [hh, ↓reduceIte]; exact hmc
    cases hw'_eq : w' with
    | nil => simp [hw'_eq] at hw'_len
    | cons b0 tl =>
      simp only [hw'_eq, List.headD_cons] at hw'_head
      subst hw'_head
      refine ⟨tl, fun c hc => ?_⟩
      have hmem : ∀ q ∈
          [((true, false :: c.1), (true, false :: c.2.1), (true, false :: c.2.2)),
           ((true, false :: c.1), (true, false :: c.2.1), (false, [])),
           ((true, false :: c.1), (true, false :: c.2.2), (false, [])),
           ((true, false :: c.2.1), (true, false :: c.2.2), (false, []))], q ∈ cs0 :=
        fun q hq => List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, hq⟩
      have hq1 := hw'_sat ((true, false :: c.1), (true, false :: c.2.1), (true, false :: c.2.2)) (hmem _ (by simp))
      have hq2 := hw'_sat ((true, false :: c.1), (true, false :: c.2.1), (false, [])) (hmem _ (by simp))
      have hq3 := hw'_sat ((true, false :: c.1), (true, false :: c.2.2), (false, [])) (hmem _ (by simp))
      have hq4 := hw'_sat ((true, false :: c.2.1), (true, false :: c.2.2), (false, [])) (hmem _ (by simp))
      simp only [hw'_eq, List.length_cons, List.length_nil, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.getD_some, beq_true, beq_self_eq_true,
        Bool.or_true, Bool.not_true, Bool.or_false] at hq1 hq2 hq3 hq4
      exact (four_nae_iff_1in3 _ _ _).mp ⟨hq1, hq2.2, hq3.2, hq4.2⟩

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R3
