import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R2
import Mathlib

/-!
# Polynomial-Time TM2 Closure of Head-Bit Extraction (`R4.H1.R2.H1.R2.H2.R1.H2.R2.H2`)
-/

namespace R4H1R2H1R2H2R1H2R2H2Proof
open ComplexityTheory Turing StateTransition
open TM2.Stmt

private lemma poly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add ihp ihq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

private lemma iterate_none {α : Type*} (f : α → Option α) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

private lemma evals_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m m' : ℕ}
    (h : Nonempty (EvalsToInTime f a b m)) (hle : m ≤ m') :
    Nonempty (EvalsToInTime f a b m') :=
  h.map fun e => ⟨e.toEvalsTo, e.steps_le_m.trans hle⟩

private lemma evals_step_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m : ℕ}
    (hstep : f a = some b) (hrest : Nonempty (EvalsToInTime f b c m)) :
    Nonempty (EvalsToInTime f a c (m + 1)) :=
  hrest.map fun e =>
    ⟨⟨e.steps + 1, by
      rw [Function.iterate_succ_apply, show flip bind f (some a) = some b from hstep]
      exact e.evals_in_steps⟩, Nat.add_le_add_right e.steps_le_m 1⟩

private lemma evals_one {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    Nonempty (EvalsToInTime f a (some b) 1) :=
  ⟨⟨⟨1, by simpa [flip] using h⟩, le_rfl⟩⟩

private lemma evals_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : Nonempty (EvalsToInTime f a (some b) m₁)) (h₂ : Nonempty (EvalsToInTime f b c m₂)) :
    Nonempty (EvalsToInTime f a c (m₁ + m₂)) := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  exact evals_mono ⟨EvalsToInTime.trans f m₁ m₂ a b c e₁ e₂⟩ (by omega)

private lemma tm2_comp_poly {α β γ αΓ βΓ γΓ : Type} [Fintype βΓ] [Inhabited βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → β} {g : β → γ}
    (hf : TM2ComputableInPolyTime ea eb f)
    (hg : TM2ComputableInPolyTime eb ec g) :
    Nonempty (TM2ComputableInPolyTime ea ec (g ∘ f)) := by
  refine ⟨?_⟩
  letI : DecidableEq hf.tm.K := hf.tm.kDecidableEq
  letI : DecidableEq hg.tm.K := hg.tm.kDecidableEq
  letI : Fintype hf.tm.K := hf.tm.kFin
  letI : Fintype hg.tm.K := hg.tm.kFin
  letI : Fintype hf.tm.Λ := hf.tm.ΛFin
  letI : Fintype hg.tm.Λ := hg.tm.ΛFin
  letI : Fintype hf.tm.σ := hf.tm.σFin
  letI : Fintype hg.tm.σ := hg.tm.σFin
  let stmtMaxPush : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ → ℕ :=
    TM2.Stmt.rec
      (motive := fun _ => ℕ)
      (fun _ _ _ n => n + 1)
      (fun _ _ _ n => n)
      (fun _ _ _ n => n)
      (fun _ _ n => n)
      (fun _ _ _ n₁ n₂ => max n₁ n₂)
      (fun _ => 0)
      0
  have hstepAux_len : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ)
      (v : hf.tm.σ) (S : ∀ k, List (hf.tm.Γ k)) (k : hf.tm.K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + stmtMaxPush q := by
    intro q
    induction q with
    | push k' fn q ih =>
      intro v S k
      have h := ih v (Function.update S k' (fn v :: S k')) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
      · simp only [Function.update_of_ne hk] at h; omega
    | peek k' fn q ih =>
      intro v S k
      exact ih (fn v (S k').head?) S k
    | pop k' fn q ih =>
      intro v S k
      have h := ih (fn v (S k').head?) (Function.update S k' (S k').tail) k
      dsimp only [TM2.stepAux, stmtMaxPush] at h ⊢
      by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
      · simp only [Function.update_of_ne hk] at h; exact h
    | load fn q ih =>
      intro v S k
      exact ih (fn v) S k
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro v S k
      dsimp only [TM2.stepAux, stmtMaxPush]
      cases fn v
      · exact (ih₂ v S k).trans (Nat.add_le_add_left (le_max_right _ _) _)
      · exact (ih₁ v S k).trans (Nat.add_le_add_left (le_max_left _ _) _)
    | goto fn =>
      intro v S k; simp [TM2.stepAux, stmtMaxPush]
    | halt =>
      intro v S k; simp [TM2.stepAux, stmtMaxPush]
  let maxP : ℕ := Finset.univ.sup fun l : hf.tm.Λ => stmtMaxPush (hf.tm.m l)
  have hiter_len : ∀ (steps : ℕ) {c c' : hf.tm.Cfg},
      (flip bind hf.tm.step)^[steps] (some c) = some c' →
      ∀ k : hf.tm.K, (c'.stk k).length ≤ (c.stk k).length + maxP * steps := by
    intro steps
    induction steps with
    | zero =>
      intro c c' h k
      simp only [Function.iterate_zero_apply, Option.some.injEq] at h
      subst h; simp
    | succ n ih =>
      intro c c' h k
      rw [Function.iterate_succ_apply] at h
      cases hs : hf.tm.step c with
      | none =>
        have : flip bind hf.tm.step (some c) = none := hs
        rw [this, iterate_none] at h; cases h
      | some c1 =>
        have : flip bind hf.tm.step (some c) = some c1 := hs
        rw [this] at h
        have hstep1 : (c1.stk k).length ≤ (c.stk k).length + maxP := by
          cases c with
          | mk l v S =>
            cases l with
            | none => simp [FinTM2.step, TM2.step] at hs
            | some l =>
              simp only [FinTM2.step, TM2.step] at hs
              injection hs with hs
              subst hs
              have h1 := hstepAux_len (hf.tm.m l) v S k
              have h2 : stmtMaxPush (hf.tm.m l) ≤ maxP :=
                Finset.le_sup (f := fun l' : hf.tm.Λ => stmtMaxPush (hf.tm.m l')) (Finset.mem_univ l)
              dsimp only
              omega
        have h2 := ih h k
        have hmul : maxP * (n + 1) = maxP * n + maxP := by ring
        omega
  let outPoly : Polynomial ℕ := Polynomial.X + Polynomial.C maxP * hf.time
  have hout_len : ∀ a : α, (eb (f a)).length ≤ outPoly.eval (ea a).length := by
    intro a
    have h := hf.outputsFun a
    have hlen := hiter_len h.steps h.evals_in_steps hf.tm.k₁
    have hout : ((haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk hf.tm.k₁).length =
        (eb (f a)).length := by
      simp [haltList]
    have hin_all : ∀ k : hf.tm.K,
        ((initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk k).length ≤
          (ea a).length := by
      intro k
      unfold initList; dsimp only
      split_ifs with hk
      · subst hk; simp
      · simp
    have hin := hin_all hf.tm.k₁
    rw [hout] at hlen
    have hmul : maxP * h.steps ≤ maxP * hf.time.eval (ea a).length :=
      Nat.mul_le_mul_left _ h.steps_le_m
    simp only [outPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  let comb : (Unit → List βΓ) → (∀ k, List (hg.tm.Γ k)) → (∀ k, List (hf.tm.Γ k)) →
      ∀ k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K,
        List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁) :=
    fun Su S₂ S₁ k => match k with
      | Sum.inl (Sum.inl u) => Su u
      | Sum.inl (Sum.inr k₂) => S₂ k₂
      | Sum.inr k₁ => S₁ k₁
  have hcomb_u : ∀ Su S₂ S₁, comb Su S₂ S₁ (Sum.inl (Sum.inl ())) = Su () := fun _ _ _ => rfl
  have hcomb_1 : ∀ Su S₂ S₁ (k₁ : hf.tm.K), comb Su S₂ S₁ (Sum.inr k₁) = S₁ k₁ := fun _ _ _ _ => rfl
  have hupd_u : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (v : List βΓ),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inl (Sum.inl ())) v =
        comb (fun _ => v) S₂ S₁ := by
    intro d Su S₂ S₁ v; funext k
    rcases k with (u | k₂) | k₁
    · cases u; rw [@Function.update_self _ _ d]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
  have hupd_2 : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (k₂ : hg.tm.K) (v : List (hg.tm.Γ k₂)),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂)) v =
        comb Su (Function.update S₂ k₂ v) S₁ := by
    intro d Su S₂ S₁ k₂ v; funext k
    rcases k with (u | k₂') | k₁
    · cases u; rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · by_cases h : k₂' = k₂
      · subst h
        have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂')) v (Sum.inl (Sum.inr k₂')) = v :=
          @Function.update_self _ _ d (Sum.inl (Sum.inr k₂')) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_self k₂' v S₂).symm
      · have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inl (Sum.inr k₂)) v (Sum.inl (Sum.inr k₂')) =
            comb Su S₂ S₁ (Sum.inl (Sum.inr k₂')) :=
          @Function.update_of_ne _ _ d (Sum.inl (Sum.inr k₂')) (Sum.inl (Sum.inr k₂)) (by simp [h]) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_of_ne h v S₂).symm
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
  have hupd_1 : ∀ (d : DecidableEq ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)) Su S₂ S₁ (k₁ : hf.tm.K) (v : List (hf.tm.Γ k₁)),
      @Function.update ((Unit ⊕ hg.tm.K) ⊕ hf.tm.K)
        (fun k => List (match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)) d (comb Su S₂ S₁) (Sum.inr k₁) v =
        comb Su S₂ (Function.update S₁ k₁ v) := by
    intro d Su S₂ S₁ k₁ v; funext k
    rcases k with (u | k₂) | k₁'
    · cases u; rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · rw [@Function.update_of_ne _ _ d _ _ (by simp)]
    · by_cases h : k₁' = k₁
      · subst h
        have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inr k₁') v (Sum.inr k₁') = v :=
          @Function.update_self _ _ d (Sum.inr k₁') v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_self k₁' v S₁).symm
      · have hl : @Function.update _ _ d (comb Su S₂ S₁) (Sum.inr k₁) v (Sum.inr k₁') =
            comb Su S₂ S₁ (Sum.inr k₁') :=
          @Function.update_of_ne _ _ d (Sum.inr k₁') (Sum.inr k₁) (by simp [h]) v (comb Su S₂ S₁)
        rw [hl]; exact (Function.update_of_ne h v S₁).symm
  let lift1 : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => push (Sum.inr k) (fun s => fn s.2) r)
      (fun k fn _ r => peek (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun k fn _ r => pop (Sum.inr k) (fun s o => (s.1, fn s.2 o)) r)
      (fun fn _ r => load (fun s => (s.1, fn s.2)) r)
      (fun fn _ _ r₁ r₂ => branch (fun s => fn s.2) r₁ r₂)
      (fun fn => goto (fun s => Sum.inl (fn s.2)))
      (goto (fun _ => Sum.inr (Sum.inl false)))
  let lift2 : TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ) :=
    TM2.Stmt.rec
      (fun k fn _ r => push (Sum.inl (Sum.inr k)) (fun s => fn s.1.2) r)
      (fun k fn _ r => peek (Sum.inl (Sum.inr k)) (fun s o => ((s.1.1, fn s.1.2 o), s.2)) r)
      (fun k fn _ r => pop (Sum.inl (Sum.inr k)) (fun s o => ((s.1.1, fn s.1.2 o), s.2)) r)
      (fun fn _ r => load (fun s => ((s.1.1, fn s.1.2), s.2)) r)
      (fun fn _ _ r₁ r₂ => branch (fun s => fn s.1.2) r₁ r₂)
      (fun fn => goto (fun s => Sum.inr (Sum.inr (fn s.1.2))))
      (load (fun s => ((none, s.1.2), s.2)) halt)
  have hstep1 : ∀ (q : TM2.Stmt hf.tm.Γ hf.tm.Λ hf.tm.σ) (vc : Option βΓ × hg.tm.σ) (v₁ : hf.tm.σ)
      Su S₂ S₁,
      TM2.stepAux (lift1 q) (vc, v₁) (comb Su S₂ S₁) =
        let res := TM2.stepAux q v₁ S₁
        ⟨some ((res.l.map Sum.inl).getD (Sum.inr (Sum.inl false))), (vc, res.var), comb Su S₂ res.stk⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_1 _]; exact ih vc v₁ Su S₂ _
    | peek k fn q ih =>
      intro vc v₁ Su S₂ S₁; exact ih vc (fn v₁ (S₁ k).head?) Su S₂ S₁
    | pop k fn q ih =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]; rw [hupd_1 _]
      exact ih vc (fn v₁ (S₁ k).head?) Su S₂ _
    | load fn q ih =>
      intro vc v₁ Su S₂ S₁; exact ih vc (fn v₁) Su S₂ S₁
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro vc v₁ Su S₂ S₁; dsimp only [lift1, TM2.stepAux]
      cases fn v₁
      · exact ih₂ vc v₁ Su S₂ S₁
      · exact ih₁ vc v₁ Su S₂ S₁
    | goto fn => intro vc v₁ Su S₂ S₁; rfl
    | halt => intro vc v₁ Su S₂ S₁; rfl
  have hstep2 : ∀ (q : TM2.Stmt hg.tm.Γ hg.tm.Λ hg.tm.σ) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ)
      Su S₂ S₁,
      TM2.stepAux (lift2 q) ((b, v₂), v₁) (comb Su S₂ S₁) =
        let res := TM2.stepAux q v₂ S₂
        ⟨res.l.map (fun l => Sum.inr (Sum.inr l)),
         ((if res.l.isSome then b else none, res.var), v₁),
         comb Su res.stk S₁⟩ := by
    intro q
    induction q with
    | push k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]; rw [hupd_2 _]; exact ih b v₂ v₁ Su _ S₁
    | peek k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; exact ih b (fn v₂ (S₂ k).head?) v₁ Su S₂ S₁
    | pop k fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]; rw [hupd_2 _]
      exact ih b (fn v₂ (S₂ k).head?) v₁ Su _ S₁
    | load fn q ih =>
      intro b v₂ v₁ Su S₂ S₁; exact ih b (fn v₂) v₁ Su S₂ S₁
    | branch fn q₁ q₂ ih₁ ih₂ =>
      intro b v₂ v₁ Su S₂ S₁; dsimp only [lift2, TM2.stepAux]
      cases fn v₂
      · exact ih₂ b v₂ v₁ Su S₂ S₁
      · exact ih₁ b v₂ v₁ Su S₂ S₁
    | goto fn => intro b v₂ v₁ Su S₂ S₁; rfl
    | halt => intro b v₂ v₁ Su S₂ S₁; rfl
  let prog : (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) →
      TM2.Stmt (fun k : (Unit ⊕ hg.tm.K) ⊕ hf.tm.K => match k with
          | Sum.inl (Sum.inl _) => βΓ
          | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
          | Sum.inr k₁ => hf.tm.Γ k₁)
        (hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ) ((Option βΓ × hg.tm.σ) × hf.tm.σ)
    | Sum.inl l₁ => lift1 (hf.tm.m l₁)
    | Sum.inr (Sum.inl false) =>
      pop (Sum.inr hf.tm.k₁) (fun s o => ((o.map hf.outputAlphabet, s.1.2), s.2)) <|
        branch (fun s => s.1.1.isSome)
          (push (Sum.inl (Sum.inl ())) (fun s => s.1.1.getD default) <| goto (fun _ => Sum.inr (Sum.inl false)))
          (goto (fun _ => Sum.inr (Sum.inl true)))
    | Sum.inr (Sum.inl true) =>
      pop (Sum.inl (Sum.inl ())) (fun s o => ((o, s.1.2), s.2)) <|
        branch (fun s => s.1.1.isSome)
          (push (Sum.inl (Sum.inr hg.tm.k₀)) (fun s => hg.inputAlphabet.invFun (s.1.1.getD default)) <|
            goto (fun _ => Sum.inr (Sum.inl true)))
          (goto (fun _ => Sum.inr (Sum.inr hg.tm.main)))
    | Sum.inr (Sum.inr l₂) => lift2 (hg.tm.m l₂)
  have hrun1 : ∀ (steps : ℕ) (vc : Option βΓ × hg.tm.σ) Su S₂ (l : hf.tm.Λ) (v v_end : hf.tm.σ)
      (S S_end : ∀ k, List (hf.tm.Γ k)),
      (flip bind hf.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inl l), (vc, v), comb Su S₂ S⟩) =
        some ⟨some (Sum.inr (Sum.inl false)), (vc, v_end), comb Su S₂ S_end⟩ := by
    intro steps
    induction steps with
    | zero => intro vc Su S₂ l v v_end S S_end heq; simp only [Function.iterate_zero_apply] at heq; cases heq
    | succ k ih =>
      intro vc Su S₂ l v v_end S S_end heq
      rw [Function.iterate_succ_apply] at heq ⊢
      have hsub : flip bind hf.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hf.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inl l), (vc, v), comb Su S₂ S⟩) =
          some (TM2.stepAux (lift1 (hf.tm.m l)) (vc, v) (comb Su S₂ S)) := rfl
      rw [hhost, hstep1]
      cases hres : TM2.stepAux (hf.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (Function.iterate_succ_apply (flip bind hf.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hf.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l1 =>
          simp only [Option.map_some, Option.getD_some]
          exact ih vc Su S₂ l1 v' v_end S' S_end heq
  have hrun2 : ∀ (steps : ℕ) (b : Option βΓ) (v₁ : hf.tm.σ) Su S₁ (l : hg.tm.Λ) (v v_end : hg.tm.σ)
      (S S_end : ∀ k, List (hg.tm.Γ k)),
      (flip bind hg.tm.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v_end, S_end⟩ →
      (flip bind (TM2.step prog))^[steps] (some ⟨some (Sum.inr (Sum.inr l)), ((b, v), v₁), comb Su S S₁⟩) =
        some ⟨none, ((none, v_end), v₁), comb Su S_end S₁⟩ := by
    intro steps
    induction steps with
    | zero => intro b v₁ Su S₁ l v v_end S S_end heq; simp only [Function.iterate_zero_apply] at heq; cases heq
    | succ k ih =>
      intro b v₁ Su S₁ l v v_end S S_end heq
      rw [Function.iterate_succ_apply] at heq ⊢
      have hsub : flip bind hg.tm.step (some ⟨some l, v, S⟩) = some (TM2.stepAux (hg.tm.m l) v S) := rfl
      rw [hsub] at heq
      have hhost : flip bind (TM2.step prog) (some ⟨some (Sum.inr (Sum.inr l)), ((b, v), v₁), comb Su S S₁⟩) =
          some (TM2.stepAux (lift2 (hg.tm.m l)) ((b, v), v₁) (comb Su S S₁)) := rfl
      rw [hhost, hstep2]
      cases hres : TM2.stepAux (hg.tm.m l) v S with
      | mk l' v' S' =>
        rw [hres] at heq
        cases l' with
        | none =>
          cases k with
          | zero =>
            simp only [Function.iterate_zero_apply, Option.some.injEq] at heq ⊢
            cases heq; rfl
          | succ k' =>
            have heq' := Eq.trans (Function.iterate_succ_apply (flip bind hg.tm.step) k' (some ⟨none, v', S'⟩)).symm heq
            have hnone : flip bind hg.tm.step (some ⟨none, v', S'⟩) = none := rfl
            rw [hnone, iterate_none] at heq'; cases heq'
        | some l2 =>
          simp only [Option.map_some, Option.isSome_some, ↓reduceIte]
          exact ih b v₁ Su S₁ l2 v' v_end S' S_end heq
  let s1 : ∀ (l : List (hf.tm.Γ hf.tm.k₁)) (k : hf.tm.K), List (hf.tm.Γ k) :=
    fun l k => if h : k = hf.tm.k₁ then h ▸ l else []
  let s2 : ∀ (l : List (hg.tm.Γ hg.tm.k₀)) (k : hg.tm.K), List (hg.tm.Γ k) :=
    fun l k => if h : k = hg.tm.k₀ then h ▸ l else []
  have hrev : ∀ (xs : List (hf.tm.Γ hf.tm.k₁)) (acc : List βΓ) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁), comb (fun _ => acc) (fun _ => []) (s1 xs)⟩
        (some ⟨some (Sum.inr (Sum.inl true)), ((none, v₂), v₁),
          comb (fun _ => (xs.map hf.outputAlphabet).reverse ++ acc) (fun _ => []) (fun _ => [])⟩)
        (xs.length + 1)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁),
          comb (fun _ => acc) (fun _ => []) (s1 [])⟩ =
          some ⟨some (Sum.inr (Sum.inl true)), ((none, v₂), v₁),
            comb (fun _ => acc) (fun _ => []) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_1]
        have hs10 : s1 [] hf.tm.k₁ = [] := by simp [s1]
        rw [hs10]
        simp only [List.head?_nil, List.tail_nil, Option.map_none, Option.isSome_none, cond_false]
        rw [hupd_1 _]
        have hs1_eq : Function.update (s1 []) hf.tm.k₁ [] = fun _ => [] := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [Function.update]
          · rw [Function.update_of_ne hk]; simp [s1, hk]
        rw [hs1_eq]
      simpa using evals_one hst
    | cons x xs ih =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl false)), ((b, v₂), v₁),
          comb (fun _ => acc) (fun _ => []) (s1 (x :: xs))⟩ =
          some ⟨some (Sum.inr (Sum.inl false)), ((some (hf.outputAlphabet x), v₂), v₁),
            comb (fun _ => hf.outputAlphabet x :: acc) (fun _ => []) (s1 xs)⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_1]
        have hs1c : s1 (x :: xs) hf.tm.k₁ = x :: xs := by simp [s1]
        rw [hs1c]
        simp only [List.head?_cons, List.tail_cons, Option.map_some, Option.isSome_some, cond_true,
          Option.getD_some]
        rw [hupd_1 _, hupd_u _]
        have hs1_eq : Function.update (s1 (x :: xs)) hf.tm.k₁ xs = s1 xs := by
          funext k
          by_cases hk : k = hf.tm.k₁
          · subst hk; simp [Function.update, s1]
          · rw [Function.update_of_ne hk]; simp [s1, hk]
        rw [hs1_eq]
      have hrest := ih (hf.outputAlphabet x :: acc) (some (hf.outputAlphabet x)) v₂ v₁
      have hcat : (xs.map hf.outputAlphabet).reverse ++ hf.outputAlphabet x :: acc =
          ((x :: xs).map hf.outputAlphabet).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  have hcopy : ∀ (ys : List βΓ) (acc : List (hg.tm.Γ hg.tm.k₀)) (b : Option βΓ) (v₂ : hg.tm.σ) (v₁ : hf.tm.σ),
      Nonempty (EvalsToInTime (TM2.step prog)
        ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁), comb (fun _ => ys) (s2 acc) (fun _ => [])⟩
        (some ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, v₂), v₁),
          comb (fun _ => []) (s2 ((ys.map hg.inputAlphabet.invFun).reverse ++ acc)) (fun _ => [])⟩)
        (ys.length + 1)) := by
    intro ys
    induction ys with
    | nil =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁),
          comb (fun _ => []) (s2 acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, v₂), v₁),
            comb (fun _ => []) (s2 acc) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_u, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond_false]
        rw [hupd_u _]
      simpa using evals_one hst
    | cons y ys ih =>
      intro acc b v₂ v₁
      have hst : TM2.step prog ⟨some (Sum.inr (Sum.inl true)), ((b, v₂), v₁),
          comb (fun _ => y :: ys) (s2 acc) (fun _ => [])⟩ =
          some ⟨some (Sum.inr (Sum.inl true)), ((some y, v₂), v₁),
            comb (fun _ => ys) (s2 (hg.inputAlphabet.invFun y :: acc)) (fun _ => [])⟩ := by
        simp only [TM2.step, prog, TM2.stepAux, hcomb_u, List.head?_cons, List.tail_cons,
          Option.isSome_some, cond_true, Option.getD_some]
        rw [hupd_u _, hupd_2 _]
        have hs2a : s2 acc hg.tm.k₀ = acc := by simp [s2]
        have hs2_eq : Function.update (s2 acc) hg.tm.k₀ (hg.inputAlphabet.invFun y :: s2 acc hg.tm.k₀) =
            s2 (hg.inputAlphabet.invFun y :: acc) := by
          rw [hs2a]
          funext k
          by_cases hk : k = hg.tm.k₀
          · subst hk; simp [Function.update, s2]
          · rw [Function.update_of_ne hk]; simp [s2, hk]
        exact congrArg (fun S => some (TM2.Cfg.mk (some (Sum.inr (Sum.inl true))) ((some y, v₂), v₁)
          (comb (fun _ => ys) S (fun _ => [])))) hs2_eq
      have hrest := ih (hg.inputAlphabet.invFun y :: acc) (some y) v₂ v₁
      have hcat : (ys.map hg.inputAlphabet.invFun).reverse ++ hg.inputAlphabet.invFun y :: acc =
          ((y :: ys).map hg.inputAlphabet.invFun).reverse ++ acc := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hcat] at hrest
      exact evals_step_trans hst hrest
  let Tpoly : Polynomial ℕ :=
    hf.time + Polynomial.C 2 * outPoly + Polynomial.C 2 + hg.time.comp outPoly
  let tmC : FinTM2 := {
    K := (Unit ⊕ hg.tm.K) ⊕ hf.tm.K
    kDecidableEq := inferInstance
    kFin := inferInstance
    k₀ := Sum.inr hf.tm.k₀
    k₁ := Sum.inl (Sum.inr hg.tm.k₁)
    Γ := fun k => match k with
      | Sum.inl (Sum.inl _) => βΓ
      | Sum.inl (Sum.inr k₂) => hg.tm.Γ k₂
      | Sum.inr k₁ => hf.tm.Γ k₁
    Λ := hf.tm.Λ ⊕ Bool ⊕ hg.tm.Λ
    main := Sum.inl hf.tm.main
    ΛFin := inferInstance
    σ := (Option βΓ × hg.tm.σ) × hf.tm.σ
    initialState := ((none, hg.tm.initialState), hf.tm.initialState)
    σFin := inferInstance
    Γk₀Fin := hf.tm.Γk₀Fin
    m := prog
  }
  exact {
    tm := tmC
    inputAlphabet := hf.inputAlphabet
    outputAlphabet := hg.outputAlphabet
    time := Tpoly
    outputsFun := fun a => Classical.choice (by
      have h1 := hf.outputsFun a
      have h2 := hg.outputsFun (f a)
      have hev1 : Nonempty (EvalsToInTime (TM2.step prog)
          ⟨some (Sum.inl hf.tm.main), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk⟩
          (some ⟨some (Sum.inr (Sum.inl false)), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk⟩)
          (hf.time.eval (ea a).length)) :=
        ⟨⟨⟨h1.steps, hrun1 h1.steps (none, hg.tm.initialState) (fun _ => []) (fun _ => [])
          hf.tm.main hf.tm.initialState hf.tm.initialState _ _ h1.evals_in_steps⟩, h1.steps_le_m⟩⟩
      have hstk_halt1 : (haltList hf.tm (List.map hf.outputAlphabet.invFun (eb (f a)))).stk =
          s1 (List.map hf.outputAlphabet.invFun (eb (f a))) := by
        funext k; unfold haltList; dsimp only [s1]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_halt1] at hev1
      have hrev1 := hrev (List.map hf.outputAlphabet.invFun (eb (f a))) [] none hg.tm.initialState hf.tm.initialState
      have hmap1 : (List.map hf.outputAlphabet.invFun (eb (f a))).map hf.outputAlphabet = eb (f a) := by
        simp [List.map_map]
      rw [hmap1, List.append_nil, List.length_map] at hrev1
      have hcopy1 := hcopy (eb (f a)).reverse [] none hg.tm.initialState hf.tm.initialState
      have hmap2 : ((eb (f a)).reverse.map hg.inputAlphabet.invFun).reverse =
          List.map hg.inputAlphabet.invFun (eb (f a)) := by
        rw [← List.map_reverse, List.reverse_reverse]
      rw [hmap2, List.append_nil, List.length_reverse] at hcopy1
      have hs2_nil : s2 [] = fun _ => [] := by
        funext k; simp only [s2]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hs2_nil] at hcopy1
      have hstk_init2 : s2 (List.map hg.inputAlphabet.invFun (eb (f a))) =
          (initList hg.tm (List.map hg.inputAlphabet.invFun (eb (f a)))).stk := by
        funext k; unfold initList; dsimp only [s2]; split_ifs with h <;> [subst h; skip] <;> rfl
      rw [hstk_init2] at hcopy1
      have hev2 : Nonempty (EvalsToInTime (TM2.step prog)
          ⟨some (Sum.inr (Sum.inr hg.tm.main)), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (initList hg.tm (List.map hg.inputAlphabet.invFun (eb (f a)))).stk (fun _ => [])⟩
          (some ⟨none, ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (haltList hg.tm (List.map hg.outputAlphabet.invFun (ec (g (f a))))).stk (fun _ => [])⟩)
          (hg.time.eval (eb (f a)).length)) :=
        ⟨⟨⟨h2.steps, hrun2 h2.steps none hf.tm.initialState (fun _ => []) (fun _ => [])
          hg.tm.main hg.tm.initialState hg.tm.initialState _ _ h2.evals_in_steps⟩, h2.steps_le_m⟩⟩
      have hcomb_init :
          initList tmC (List.map hf.inputAlphabet.invFun (ea a)) =
          ⟨some (Sum.inl hf.tm.main), ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => []) (fun _ => [])
              (initList hf.tm (List.map hf.inputAlphabet.invFun (ea a))).stk⟩ := by
        unfold initList; congr 1; funext k
        rcases k with (⟨⟩ | k₂) | k₁
        · rfl
        · rfl
        · dsimp only [tmC, comb]
          by_cases h1' : k₁ = hf.tm.k₀
          · subst h1'; simp only [↓reduceDIte]
          · simp only [h1', Sum.inr.injEq, ↓reduceDIte]
      have hcomb_halt :
          haltList tmC (List.map hg.outputAlphabet.invFun (ec (g (f a)))) =
          ⟨none, ((none, hg.tm.initialState), hf.tm.initialState),
            comb (fun _ => [])
              (haltList hg.tm (List.map hg.outputAlphabet.invFun (ec (g (f a))))).stk (fun _ => [])⟩ := by
        unfold haltList; congr 1; funext k
        rcases k with (⟨⟩ | k₂) | k₁
        · rfl
        · dsimp only [tmC, comb]
          by_cases h1' : k₂ = hg.tm.k₁
          · subst h1'; simp only [↓reduceDIte]
          · simp only [h1', Sum.inl.injEq, Sum.inr.injEq, ↓reduceDIte]
        · rfl
      have hchain := evals_trans (evals_trans (evals_trans hev1 hrev1) hcopy1) hev2
      have hlen_le := hout_len a
      have hg_le : hg.time.eval (eb (f a)).length ≤ (hg.time.comp outPoly).eval (ea a).length := by
        rw [Polynomial.eval_comp]
        exact poly_eval_mono hg.time hlen_le
      have htime : hf.time.eval (ea a).length + ((eb (f a)).length + 1) + ((eb (f a)).length + 1) +
          hg.time.eval (eb (f a)).length ≤ Tpoly.eval (ea a).length := by
        simp only [Tpoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        omega
      have hres := evals_mono hchain htime
      change Nonempty (EvalsToInTime (TM2.step prog)
        (initList tmC (List.map hf.inputAlphabet.invFun (ea a)))
        (some (haltList tmC (List.map hg.outputAlphabet.invFun (ec (g (f a))))))
        (Tpoly.eval (ea a).length))
      rw [hcomb_init, hcomb_halt]
      exact hres)
  }


private def headDFinTM2 : FinTM2 where
  K := Bool
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := false
  k₁ := true
  Γ := fun _ => Bool
  Λ := Bool
  main := false
  ΛFin := inferInstance
  σ := Option Bool
  initialState := none
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := fun st =>
    if !st then
      TM2.Stmt.pop false (fun _ o => o)
        (TM2.Stmt.push true (fun o => o.getD false)
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => true)))
    else
      TM2.Stmt.pop false (fun _ o => o)
        (TM2.Stmt.branch Option.isSome
          (TM2.Stmt.load (fun _ => none) (TM2.Stmt.goto fun _ => true))
          (TM2.Stmt.load (fun _ => none) TM2.Stmt.halt))

private def mkHeadCfg (l : Option Bool) (inp out : List Bool) : headDFinTM2.Cfg :=
  ⟨l, none, fun k : Bool => if k then out else inp⟩

private lemma headDFinTM2_drain (inp out : List Bool) :
    Nonempty (EvalsToInTime headDFinTM2.step (mkHeadCfg (some true) inp out)
      (some (mkHeadCfg none [] out)) (inp.length + 1)) := by
  induction inp with
  | nil =>
    refine evals_one ?_
    change TM2.step headDFinTM2.m (mkHeadCfg (some true) [] out) = some (mkHeadCfg none [] out)
    simp only [TM2.step, headDFinTM2, TM2.stepAux, mkHeadCfg, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
    congr 1; congr 1; funext (k : Bool); cases k <;> rfl
  | cons x xs ih =>
    have hst : headDFinTM2.step (mkHeadCfg (some true) (x :: xs) out) =
        some (mkHeadCfg (some true) xs out) := by
      change TM2.step headDFinTM2.m (mkHeadCfg (some true) (x :: xs) out) = some (mkHeadCfg (some true) xs out)
      simp only [TM2.step, headDFinTM2, TM2.stepAux, mkHeadCfg, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
      congr 1; congr 1; funext (k : Bool); cases k <;> rfl
    exact evals_mono (evals_step_trans hst ih) (by simp only [List.length_cons]; omega)

private noncomputable def headDMachine : TM2ComputableInPolyTime (id : List Bool → List Bool) (fun b : Bool => [b])
    (fun bs : List Bool => bs.headD false) where
  tm := headDFinTM2
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C 2
  outputsFun := fun bs => Classical.choice (by
    have hstep1 : headDFinTM2.step (mkHeadCfg (some false) bs []) =
        some (mkHeadCfg (some true) bs.tail [bs.headD false]) := by
      change TM2.step headDFinTM2.m (mkHeadCfg (some false) bs []) =
        some (mkHeadCfg (some true) bs.tail [bs.headD false])
      cases bs with
      | nil =>
        simp only [TM2.step, headDFinTM2, TM2.stepAux, mkHeadCfg, Bool.not_false, ↓reduceIte]
        congr 1; congr 1; funext (k : Bool); cases k <;> rfl
      | cons b t =>
        simp only [TM2.step, headDFinTM2, TM2.stepAux, mkHeadCfg, Bool.not_false, ↓reduceIte]
        congr 1; congr 1; funext (k : Bool); cases k <;> rfl
    have hgoal := evals_mono (evals_step_trans hstep1 (headDFinTM2_drain bs.tail [bs.headD false]))
      (show bs.tail.length + 1 + 1 ≤ (Polynomial.X + Polynomial.C 2).eval (id bs).length by
        simp [List.length_tail]; omega)
    change Nonempty (EvalsToInTime headDFinTM2.step _ _ _)
    dsimp only [Option.map, id]
    have hinit : initList headDFinTM2 (List.map (Equiv.refl Bool).invFun bs) = mkHeadCfg (some false) bs [] := by
      unfold initList mkHeadCfg; congr 1; funext (k : Bool); cases k <;> simp [headDFinTM2] <;> try rfl
    have hhalt : haltList headDFinTM2 (List.map (Equiv.refl Bool).invFun [bs.headD false]) =
        mkHeadCfg none [] [bs.headD false] := by
      unfold haltList mkHeadCfg; congr 1
    rw [hinit, hhalt]
    exact hgoal)

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R2.H2 := by
  intro rsaInv ⟨hInv⟩
  exact tm2_comp_poly hInv headDMachine

end R4H1R2H1R2H2R1H2R2H2Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R2.H2 :=
  R4H1R2H1R2H2R1H2R2H2Proof.h2_main
