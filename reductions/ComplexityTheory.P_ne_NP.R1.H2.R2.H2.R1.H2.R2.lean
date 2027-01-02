import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2
-- Credit: @Zauberio

/-!
# Decision Monotone (Positive) NAE-3-SAT to Signed-Unary NAE-3-SAT (`ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2`)

Reduces `ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R1.H2` (`¬ IsPolyTime LN` for signed-unary NAE-3-SAT) to Decision Monotone NAE-3-SAT
(`H1`: positive unary-indexed triples `List (List Bool × List Bool × List Bool) → Bool`), proving
exact parser round-trip `formula (enc F).length (enc F) = some ...` and semantic equivalence
`LN (enc F) = LPosNAE F`, leaving polynomial-time composition closure (`H2`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R2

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


/-- Decision Monotone (Positive) NAE-3-SAT is not in P. -/
def H1 : Prop :=
  let LPosNAE := fun (F : List (List Bool × List Bool × List Bool)) =>
    @decide (∃ w : List Bool, ∀ c ∈ F,
      let b1 := w[c.1.length]?.getD false
      let b2 := w[c.2.1.length]?.getD false
      let b3 := w[c.2.2.length]?.getD false
      (b1 || b2 || b3) = true ∧ (!b1 || !b2 || !b3) = true) (Classical.propDecidable _)
  ¬ IsPolyTime LPosNAE

/-- Polynomial-time closure of composing a `LN` decider with positive signed-unary encoding. -/
def H2 : Prop :=
  ∀ LN : List Bool → Bool, IsPolyTime LN →
    IsPolyTime (fun F : List (List Bool × List Bool × List Bool) =>
      LN ((F.map fun c =>
        (true :: (c.1.map (fun _ => true) ++ [false])) ++
        (true :: (c.2.1.map (fun _ => true) ++ [false])) ++
        (true :: (c.2.2.map (fun _ => true) ++ [false]))).flatten))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1.H2 := by
  intro hPos hComp hLN
  apply hPos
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
  let encPos : List (List Bool × List Bool × List Bool) → List Bool := fun F =>
    (F.map fun c =>
      (true :: (c.1.map (fun _ => true) ++ [false])) ++
      (true :: (c.2.1.map (fun _ => true) ++ [false])) ++
      (true :: (c.2.2.map (fun _ => true) ++ [false]))).flatten
  have hEncPoly : IsPolyTime (fun F => LN (encPos F)) := hComp LN hLN
  have hMapEq : ∀ F : List (List Bool × List Bool × List Bool),
      encFrm (F.map fun c => ((true, c.1), (true, c.2.1), (true, c.2.2))) = encPos F := by
    intro F; simp [encFrm, encCl, encLit, encPos, List.map_map, Function.comp_def]
  convert hEncPoly using 1
  funext F
  change @decide (∃ w : List Bool, ∀ c ∈ F,
      let b1 := w[c.1.length]?.getD false
      let b2 := w[c.2.1.length]?.getD false
      let b3 := w[c.2.2.length]?.getD false
      (b1 || b2 || b3) = true ∧ (!b1 || !b2 || !b3) = true) (Classical.propDecidable _) = LN (encPos F)
  rw [← hMapEq F]
  dsimp only [LN, RN, bnd]
  set cs0 := F.map fun c => ((true, c.1), (true, c.2.1), (true, c.2.2))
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
  · rintro ⟨w, hw⟩
    refine ⟨w.take (x.length + 1) ++ List.replicate (x.length + 1 - w.length) false, ?_, ?_⟩
    · simp; omega
    · rw [hFrm]; dsimp only; rw [hBnd]
      simp only [List.length_append, List.length_take, List.length_replicate,
        show min (x.length + 1) w.length + (x.length + 1 - w.length) = x.length + 1 by omega,
        decide_true, Bool.true_and, List.all_eq_true]
      intro c hc
      rcases List.mem_map.mp hc with ⟨c1, hc1, rfl⟩
      rcases List.mem_map.mp hc1 with ⟨c0, hc0, rfl⟩
      obtain ⟨h1, h2, h3⟩ := encFrm_mem_lt cs0 (List.mem_map.mpr ⟨c0, hc0, rfl⟩)
      obtain ⟨ha, hb⟩ := hw c0 hc0
      dsimp only
      rw [pad_getD w (x.length + 1) _ h1, pad_getD w (x.length + 1) _ h2, pad_getD w (x.length + 1) _ h3]
      simp [beq_true, ha, hb]
  · rintro ⟨w, hlen, hrn⟩
    rw [hFrm] at hrn; dsimp only at hrn; rw [hBnd] at hrn
    simp only [hlen, decide_true, Bool.true_and, List.all_eq_true] at hrn
    refine ⟨w, fun c hc => ?_⟩
    have hmc := hrn ((true, c.1.length), (true, c.2.1.length), (true, c.2.2.length))
      (List.mem_map.mpr ⟨((true, c.1), (true, c.2.1), (true, c.2.2)), List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩)
    simpa [beq_true, Bool.and_eq_true] using hmc

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R2
