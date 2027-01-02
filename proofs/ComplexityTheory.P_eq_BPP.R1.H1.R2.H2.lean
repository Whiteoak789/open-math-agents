import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R2

-- Step ComplexityTheory.P_eq_BPP.R1.H1.R2.H2: hypothesis H2 of reduction ComplexityTheory.P_eq_BPP.R1.H1.R2
-- Credit: @PythonProgrammer77
-- Constructive FinTM2 polynomial-time arithmetic-coding oracle decoder proving H2.

namespace OMA_BPP_H2_Proof

open Turing Computability StateTransition

/-! ## Section 1: Composable FinTM2 Block Framework -/

section BlockFramework

variable {K : Type} [DecidableEq K] {Γ : K → Type} {σ : Type}

/-- A finite TM2 program block over fixed stacks `(K, Γ)` and register state `σ`.
Halting (`none` label) represents returning control from the block. -/
structure Block (K : Type) (Γ : K → Type) (σ : Type) where
  Λ : Type
  [ΛFin : Fintype Λ]
  entry : Λ
  m : Λ → TM2.Stmt Γ Λ σ

instance (B : Block K Γ σ) : Fintype B.Λ := B.ΛFin

/-- `BlockRun B v S v' S' t` means running `B` from `(v, S)` terminates at `(v', S')` in `≤ t` steps. -/
def BlockRun (B : Block K Γ σ) (v : σ) (S : ∀ k, List (Γ k))
    (v' : σ) (S' : ∀ k, List (Γ k)) (t : ℕ) : Prop :=
  ∃ n ≤ t, (flip bind (TM2.step B.m))^[n] (some ⟨some B.entry, v, S⟩) = some ⟨none, v', S'⟩

lemma BlockRun.mono {B : Block K Γ σ} {v v' : σ} {S S' : ∀ k, List (Γ k)} {t₁ t₂ : ℕ}
    (h : BlockRun B v S v' S' t₁) (hle : t₁ ≤ t₂) : BlockRun B v S v' S' t₂ :=
  let ⟨n, hn, he⟩ := h
  ⟨n, hn.trans hle, he⟩

lemma iter_bind_none {α : Type*} (f : α → Option α) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iter_bind_none f n

/-- Map labels inside a `TM2.Stmt`, replacing `.halt` with `onHalt`. -/
def mapStmt {Λ₁ Λ₂ : Type} (f : Λ₁ → Λ₂) (onHalt : TM2.Stmt Γ Λ₂ σ) :
    TM2.Stmt Γ Λ₁ σ → TM2.Stmt Γ Λ₂ σ
  | .push k g q => .push k g (mapStmt f onHalt q)
  | .peek k g q => .peek k g (mapStmt f onHalt q)
  | .pop k g q => .pop k g (mapStmt f onHalt q)
  | .load g q => .load g (mapStmt f onHalt q)
  | .branch g q₁ q₂ => .branch g (mapStmt f onHalt q₁) (mapStmt f onHalt q₂)
  | .goto g => .goto (fun v => f (g v))
  | .halt => onHalt

def mapCfgExit {Λ₁ Λ₂ : Type} (f : Λ₁ → Λ₂) (l_exit : Λ₂) :
    TM2.Cfg Γ Λ₁ σ → TM2.Cfg Γ Λ₂ σ
  | ⟨some l, v, S⟩ => ⟨some (f l), v, S⟩
  | ⟨none, v, S⟩ => ⟨some l_exit, v, S⟩

def mapCfgHalt {Λ₁ Λ₂ : Type} (f : Λ₁ → Λ₂) :
    TM2.Cfg Γ Λ₁ σ → TM2.Cfg Γ Λ₂ σ
  | ⟨some l, v, S⟩ => ⟨some (f l), v, S⟩
  | ⟨none, v, S⟩ => ⟨none, v, S⟩

lemma stepAux_mapStmt_exit {Λ₁ Λ₂ : Type} (f : Λ₁ → Λ₂) (l_exit : Λ₂)
    (q : TM2.Stmt Γ Λ₁ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (mapStmt f (.goto fun _ => l_exit) q) v S =
      mapCfgExit f l_exit (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k g q ih => exact ih v _
  | peek k g q ih => exact ih _ S
  | pop k g q ih => exact ih _ _
  | load g q ih => exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
      simp only [mapStmt, TM2.stepAux]
      cases g v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto g => rfl
  | halt => rfl

lemma stepAux_mapStmt_halt {Λ₁ Λ₂ : Type} (f : Λ₁ → Λ₂)
    (q : TM2.Stmt Γ Λ₁ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (mapStmt f .halt q) v S =
      mapCfgHalt f (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k g q ih => exact ih v _
  | peek k g q ih => exact ih _ S
  | pop k g q ih => exact ih _ _
  | load g q ih => exact ih _ S
  | branch g q₁ q₂ ih₁ ih₂ =>
      simp only [mapStmt, TM2.stepAux]
      cases g v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto g => rfl
  | halt => rfl

lemma sim_exit {Λ₁ Λ₂ : Type} {M₁ : Λ₁ → TM2.Stmt Γ Λ₁ σ} {M₂ : Λ₂ → TM2.Stmt Γ Λ₂ σ}
    (f : Λ₁ → Λ₂) (l_exit : Λ₂)
    (hm : ∀ l, M₂ (f l) = mapStmt f (.goto fun _ => l_exit) (M₁ l)) :
    ∀ (n : ℕ) (l : Λ₁) (v : σ) (S : ∀ k, List (Γ k)) (v' : σ) (S' : ∀ k, List (Γ k)),
      (flip bind (TM2.step M₁))^[n] (some ⟨some l, v, S⟩) = some ⟨none, v', S'⟩ →
      (flip bind (TM2.step M₂))^[n] (some ⟨some (f l), v, S⟩) = some ⟨some l_exit, v', S'⟩
  | 0, l, v, S, v', S', h => by simp at h
  | n + 1, l, v, S, v', S', h => by
      rw [Function.iterate_succ_apply] at h ⊢
      have h1 : flip bind (TM2.step M₁) (some ⟨some l, v, S⟩) = some (TM2.stepAux (M₁ l) v S) := rfl
      have h2 : flip bind (TM2.step M₂) (some ⟨some (f l), v, S⟩) =
          some (mapCfgExit f l_exit (TM2.stepAux (M₁ l) v S)) := by
        change some (TM2.stepAux (M₂ (f l)) v S) = _
        rw [hm l, stepAux_mapStmt_exit]
      rw [h1] at h
      rw [h2]
      rcases hc : TM2.stepAux (M₁ l) v S with ⟨opt, v₁, S₁⟩
      rw [hc] at h
      cases opt with
      | none =>
          cases n with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq, TM2.Cfg.mk.injEq] at h
              rcases h with ⟨_, rfl, rfl⟩
              rfl
          | succ m =>
              rw [Function.iterate_succ_apply] at h
              change (flip bind (TM2.step M₁))^[m] none = _ at h
              rw [iter_bind_none] at h
              cases h
      | some l₁ =>
          exact sim_exit f l_exit hm n l₁ v₁ S₁ v' S' h

lemma sim_halt {Λ₁ Λ₂ : Type} {M₁ : Λ₁ → TM2.Stmt Γ Λ₁ σ} {M₂ : Λ₂ → TM2.Stmt Γ Λ₂ σ}
    (f : Λ₁ → Λ₂)
    (hm : ∀ l, M₂ (f l) = mapStmt f .halt (M₁ l)) :
    ∀ (n : ℕ) (l : Λ₁) (v : σ) (S : ∀ k, List (Γ k)) (v' : σ) (S' : ∀ k, List (Γ k)),
      (flip bind (TM2.step M₁))^[n] (some ⟨some l, v, S⟩) = some ⟨none, v', S'⟩ →
      (flip bind (TM2.step M₂))^[n] (some ⟨some (f l), v, S⟩) = some ⟨none, v', S'⟩
  | 0, l, v, S, v', S', h => by simp at h
  | n + 1, l, v, S, v', S', h => by
      rw [Function.iterate_succ_apply] at h ⊢
      have h1 : flip bind (TM2.step M₁) (some ⟨some l, v, S⟩) = some (TM2.stepAux (M₁ l) v S) := rfl
      have h2 : flip bind (TM2.step M₂) (some ⟨some (f l), v, S⟩) =
          some (mapCfgHalt f (TM2.stepAux (M₁ l) v S)) := by
        change some (TM2.stepAux (M₂ (f l)) v S) = _
        rw [hm l, stepAux_mapStmt_halt]
      rw [h1] at h
      rw [h2]
      rcases hc : TM2.stepAux (M₁ l) v S with ⟨opt, v₁, S₁⟩
      rw [hc] at h
      cases opt with
      | none =>
          cases n with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq, TM2.Cfg.mk.injEq] at h
              rcases h with ⟨_, rfl, rfl⟩
              rfl
          | succ m =>
              rw [Function.iterate_succ_apply] at h
              change (flip bind (TM2.step M₁))^[m] none = _ at h
              rw [iter_bind_none] at h
              cases h
      | some l₁ =>
          exact sim_halt f hm n l₁ v₁ S₁ v' S' h

/-- Single-step block executing a straight-line statement (terminating in `.halt`). -/
def Block.single (q : TM2.Stmt Γ Unit σ) : Block K Γ σ where
  Λ := Unit
  entry := ()
  m _ := q

lemma Block.run_single (q : TM2.Stmt Γ Unit σ) (v : σ) (S : ∀ k, List (Γ k))
    (v' : σ) (S' : ∀ k, List (Γ k))
    (h : TM2.stepAux q v S = ⟨none, v', S'⟩) :
    BlockRun (Block.single q) v S v' S' 1 := by
  refine ⟨1, le_rfl, ?_⟩
  change some (TM2.stepAux q v S) = some ⟨none, v', S'⟩
  rw [h]

/-- Sequential composition of two blocks. -/
def Block.seq (B₁ B₂ : Block K Γ σ) : Block K Γ σ where
  Λ := B₁.Λ ⊕ B₂.Λ
  entry := Sum.inl B₁.entry
  m
    | Sum.inl l => mapStmt Sum.inl (.goto fun _ => Sum.inr B₂.entry) (B₁.m l)
    | Sum.inr l => mapStmt Sum.inr .halt (B₂.m l)

lemma BlockRun.seq {B₁ B₂ : Block K Γ σ} {v v₁ v₂ : σ}
    {S S₁ S₂ : ∀ k, List (Γ k)} {t₁ t₂ : ℕ}
    (h₁ : BlockRun B₁ v S v₁ S₁ t₁) (h₂ : BlockRun B₂ v₁ S₁ v₂ S₂ t₂) :
    BlockRun (B₁.seq B₂) v S v₂ S₂ (t₁ + t₂) := by
  rcases h₁ with ⟨n₁, hn₁, he₁⟩
  rcases h₂ with ⟨n₂, hn₂, he₂⟩
  refine ⟨n₂ + n₁, by omega, ?_⟩
  rw [Function.iterate_add_apply]
  have s1 := sim_exit (M₁ := B₁.m) (M₂ := (B₁.seq B₂).m) Sum.inl (Sum.inr B₂.entry)
    (fun _ => rfl) n₁ B₁.entry v S v₁ S₁ he₁
  rw [show (B₁.seq B₂).entry = Sum.inl B₁.entry from rfl, s1]
  exact sim_halt (M₁ := B₂.m) (M₂ := (B₁.seq B₂).m) Sum.inr
    (fun _ => rfl) n₂ B₂.entry v₁ S₁ v₂ S₂ he₂

/-- Conditional branch between two blocks. -/
def Block.ite (cond : σ → Bool) (B₁ B₂ : Block K Γ σ) : Block K Γ σ where
  Λ := Option (B₁.Λ ⊕ B₂.Λ)
  entry := none
  m
    | none => .branch cond (.goto fun _ => some (Sum.inl B₁.entry))
        (.goto fun _ => some (Sum.inr B₂.entry))
    | some (Sum.inl l) => mapStmt (fun x => some (Sum.inl x)) .halt (B₁.m l)
    | some (Sum.inr l) => mapStmt (fun x => some (Sum.inr x)) .halt (B₂.m l)

lemma Block.run_ite_true {cond : σ → Bool} {B₁ B₂ : Block K Γ σ} {v v' : σ}
    {S S' : ∀ k, List (Γ k)} {t : ℕ}
    (hc : cond v = true) (h₁ : BlockRun B₁ v S v' S' t) :
    BlockRun (Block.ite cond B₁ B₂) v S v' S' (t + 1) := by
  rcases h₁ with ⟨n, hn, he⟩
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply]
  have step0 : flip bind (TM2.step (Block.ite cond B₁ B₂).m)
      (some ⟨some (Block.ite cond B₁ B₂).entry, v, S⟩) =
      some ⟨some (some (Sum.inl B₁.entry)), v, S⟩ := by
    change some (TM2.stepAux ((Block.ite cond B₁ B₂).m none) v S) = _
    simp [Block.ite, hc]
  rw [step0]
  exact sim_halt (M₁ := B₁.m) (M₂ := (Block.ite cond B₁ B₂).m)
    (fun x => some (Sum.inl x)) (fun _ => rfl) n B₁.entry v S v' S' he

lemma Block.run_ite_false {cond : σ → Bool} {B₁ B₂ : Block K Γ σ} {v v' : σ}
    {S S' : ∀ k, List (Γ k)} {t : ℕ}
    (hc : cond v = false) (h₂ : BlockRun B₂ v S v' S' t) :
    BlockRun (Block.ite cond B₁ B₂) v S v' S' (t + 1) := by
  rcases h₂ with ⟨n, hn, he⟩
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply]
  have step0 : flip bind (TM2.step (Block.ite cond B₁ B₂).m)
      (some ⟨some (Block.ite cond B₁ B₂).entry, v, S⟩) =
      some ⟨some (some (Sum.inr B₂.entry)), v, S⟩ := by
    change some (TM2.stepAux ((Block.ite cond B₁ B₂).m none) v S) = _
    simp [Block.ite, hc]
  rw [step0]
  exact sim_halt (M₁ := B₂.m) (M₂ := (Block.ite cond B₁ B₂).m)
    (fun x => some (Sum.inr x)) (fun _ => rfl) n B₂.entry v S v' S' he

/-- While loop: check `cond` on the current register state; if true run `body` and repeat; if false exit. -/
def Block.while (cond : σ → Bool) (body : Block K Γ σ) : Block K Γ σ where
  Λ := Option body.Λ
  entry := none
  m
    | none => .branch cond (.goto fun _ => some body.entry) .halt
    | some l => mapStmt some (.goto fun _ => none) (body.m l)

lemma Block.run_while_false {cond : σ → Bool} {body : Block K Γ σ} (v : σ) (S : ∀ k, List (Γ k))
    (hc : cond v = false) :
    BlockRun (Block.while cond body) v S v S 1 := by
  refine ⟨1, le_rfl, ?_⟩
  change some (TM2.stepAux ((Block.while cond body).m none) v S) = _
  simp [Block.while, hc]

lemma Block.run_while_step {cond : σ → Bool} {body : Block K Γ σ} {v v₁ v₂ : σ}
    {S S₁ S₂ : ∀ k, List (Γ k)} {t₁ t₂ : ℕ}
    (hc : cond v = true)
    (hbody : BlockRun body v S v₁ S₁ t₁)
    (hrest : BlockRun (Block.while cond body) v₁ S₁ v₂ S₂ t₂) :
    BlockRun (Block.while cond body) v S v₂ S₂ (t₁ + 1 + t₂) := by
  rcases hbody with ⟨n₁, hn₁, he₁⟩
  rcases hrest with ⟨n₂, hn₂, he₂⟩
  refine ⟨n₂ + (n₁ + 1), by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply]
  have step0 : flip bind (TM2.step (Block.while cond body).m)
      (some ⟨some (Block.while cond body).entry, v, S⟩) =
      some ⟨some (some body.entry), v, S⟩ := by
    change some (TM2.stepAux ((Block.while cond body).m none) v S) = _
    simp [Block.while, hc]
  rw [step0]
  have s1 := sim_exit (M₁ := body.m) (M₂ := (Block.while cond body).m)
    some none (fun _ => rfl) n₁ body.entry v S v₁ S₁ he₁
  rw [s1]
  exact he₂

/-- `whilePeek k setFlag getFlag body` peeks stack `k` via `setFlag`, branches on `getFlag`,
runs `body`, and loops. -/
def Block.whilePeek (k : K) (setFlag : σ → Option (Γ k) → σ) (getFlag : σ → Bool)
    (body : Block K Γ σ) : Block K Γ σ where
  Λ := Option body.Λ
  entry := none
  m
    | none => .peek k setFlag (.branch getFlag (.goto fun _ => some body.entry) .halt)
    | some l => mapStmt some (.goto fun _ => none) (body.m l)

lemma Block.run_whilePeek_false {k : K} {setFlag : σ → Option (Γ k) → σ} {getFlag : σ → Bool}
    {body : Block K Γ σ} (v : σ) (S : ∀ k, List (Γ k))
    (hc : getFlag (setFlag v (S k).head?) = false) :
    BlockRun (Block.whilePeek k setFlag getFlag body) v S (setFlag v (S k).head?) S 1 := by
  refine ⟨1, le_rfl, ?_⟩
  change some (TM2.stepAux ((Block.whilePeek k setFlag getFlag body).m none) v S) = _
  simp [Block.whilePeek, hc]

lemma Block.run_whilePeek_step {k : K} {setFlag : σ → Option (Γ k) → σ} {getFlag : σ → Bool}
    {body : Block K Γ σ} {v v₁ v₂ : σ} {S S₁ S₂ : ∀ k, List (Γ k)} {t₁ t₂ : ℕ}
    (hc : getFlag (setFlag v (S k).head?) = true)
    (hbody : BlockRun body (setFlag v (S k).head?) S v₁ S₁ t₁)
    (hrest : BlockRun (Block.whilePeek k setFlag getFlag body) v₁ S₁ v₂ S₂ t₂) :
    BlockRun (Block.whilePeek k setFlag getFlag body) v S v₂ S₂ (t₁ + 1 + t₂) := by
  rcases hbody with ⟨n₁, hn₁, he₁⟩
  rcases hrest with ⟨n₂, hn₂, he₂⟩
  refine ⟨n₂ + (n₁ + 1), by omega, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_succ_apply]
  have step0 : flip bind (TM2.step (Block.whilePeek k setFlag getFlag body).m)
      (some ⟨some (Block.whilePeek k setFlag getFlag body).entry, v, S⟩) =
      some ⟨some (some body.entry), setFlag v (S k).head?, S⟩ := by
    change some (TM2.stepAux ((Block.whilePeek k setFlag getFlag body).m none) v S) = _
    simp [Block.whilePeek, hc]
  rw [step0]
  have s1 := sim_exit (M₁ := body.m) (M₂ := (Block.whilePeek k setFlag getFlag body).m)
    some none (fun _ => rfl) n₁ body.entry (setFlag v (S k).head?) S v₁ S₁ he₁
  rw [s1]
  exact he₂

end BlockFramework

/-! ## Section 1b: Oracle Lifting (`liftR`) -/

section LiftOracle

variable {K₁ : Type} [DecidableEq K₁] {Γ₁ : K₁ → Type} {σ₁ : Type}

def combineStk {K₂ : Type} {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) :
    ∀ k : K₁ ⊕ K₂, List (Sum.elim Γ₁ Γ₂ k)
  | Sum.inl k => S₁ k
  | Sum.inr k => S₂ k

lemma update_combineStk_inr {K₂ : Type} [DecidableEq K₂] {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₂) (xs : List (Γ₂ k)) :
    Function.update (combineStk (Γ₁ := Γ₁) S₁ S₂) (Sum.inr k) xs =
      combineStk S₁ (Function.update S₂ k xs) := by
  funext x
  cases x with
  | inl a => simp [combineStk, Function.update]
  | inr b =>
      by_cases h : b = k
      · subst h; simp [combineStk, Function.update]
      · simp [combineStk, Function.update, h]

lemma update_combineStk_inl {K₂ : Type} [DecidableEq K₂] {Γ₂ : K₂ → Type}
    (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (Γ₂ k)) (k : K₁) (xs : List (Γ₁ k)) :
    Function.update (combineStk (Γ₁ := Γ₁) S₁ S₂) (Sum.inl k) xs =
      combineStk (Function.update S₁ k xs) S₂ := by
  funext x
  cases x with
  | inl a =>
      by_cases h : a = k
      · subst h; simp [combineStk, Function.update]
      · simp [combineStk, Function.update, h]
  | inr b => simp [combineStk, Function.update]

def liftStmtR (M : FinTM2) :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (Sum.elim Γ₁ M.Γ) M.Λ (σ₁ × M.σ)
  | .push k f q => .push (Sum.inr k) (fun s => f s.2) (liftStmtR M q)
  | .peek k f q => .peek (Sum.inr k) (fun s o => (s.1, f s.2 o)) (liftStmtR M q)
  | .pop k f q => .pop (Sum.inr k) (fun s o => (s.1, f s.2 o)) (liftStmtR M q)
  | .load f q => .load (fun s => (s.1, f s.2)) (liftStmtR M q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (liftStmtR M q₁) (liftStmtR M q₂)
  | .goto f => .goto (fun s => f s.2)
  | .halt => .halt

lemma stepAux_liftStmtR (M : FinTM2) (q : TM2.Stmt M.Γ M.Λ M.σ)
    (v₁ : σ₁) (v₂ : M.σ) (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmtR (Γ₁ := Γ₁) (σ₁ := σ₁) M q) (v₁, v₂) (combineStk S₁ S₂) =
      ⟨(TM2.stepAux q v₂ S₂).l, (v₁, (TM2.stepAux q v₂ S₂).var),
        combineStk S₁ (TM2.stepAux q v₂ S₂).stk⟩ := by
  induction q generalizing v₂ S₂ with
  | push k f q ih =>
      exact (congrArg (TM2.stepAux _ _) (update_combineStk_inr S₁ S₂ k (f v₂ :: S₂ k))).trans
        (ih v₂ _)
  | peek k f q ih =>
      exact ih _ S₂
  | pop k f q ih =>
      exact (congrArg (TM2.stepAux _ _) (update_combineStk_inr S₁ S₂ k (S₂ k).tail)).trans
        (ih _ _)
  | load f q ih =>
      simp only [liftStmtR, TM2.stepAux]
      exact ih _ S₂
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [liftStmtR, TM2.stepAux]
      cases f v₂ <;> [exact ih₂ v₂ S₂; exact ih₁ v₂ S₂]
  | goto f => rfl
  | halt => rfl

def liftBlockR (M : FinTM2) : Block (K₁ ⊕ M.K) (Sum.elim Γ₁ M.Γ) (σ₁ × M.σ) where
  Λ := M.Λ
  ΛFin := M.ΛFin
  entry := M.main
  m l := liftStmtR M (M.m l)

lemma sim_liftBlockR (M : FinTM2) (v₁ : σ₁) (S₁ : ∀ k, List (Γ₁ k)) :
    ∀ (n : ℕ) (l : Option M.Λ) (v₂ : M.σ) (S₂ : ∀ k, List (M.Γ k))
      (v₂' : M.σ) (S₂' : ∀ k, List (M.Γ k)),
      (flip bind M.step)^[n] (some ⟨l, v₂, S₂⟩) = some ⟨none, v₂', S₂'⟩ →
      (flip bind (TM2.step (liftBlockR (Γ₁ := Γ₁) (σ₁ := σ₁) M).m))^[n]
        (some ⟨l, (v₁, v₂), combineStk S₁ S₂⟩) =
        some ⟨none, (v₁, v₂'), combineStk S₁ S₂'⟩
  | 0, l, v₂, S₂, v₂', S₂', h => by
      injection h with hcfg
      cases hcfg
      rfl
  | n + 1, l, v₂, S₂, v₂', S₂', h => by
      rw [Function.iterate_succ_apply] at h ⊢
      cases l with
      | none =>
          change (flip bind M.step)^[n] none = _ at h
          rw [iter_bind_none] at h
          cases h
      | some l₀ =>
          have h1 : flip bind M.step (some ⟨some l₀, v₂, S₂⟩) = some (TM2.stepAux (M.m l₀) v₂ S₂) := rfl
          have h2 : flip bind (TM2.step (liftBlockR (Γ₁ := Γ₁) (σ₁ := σ₁) M).m)
              (some ⟨some l₀, (v₁, v₂), combineStk S₁ S₂⟩) =
              some ⟨(TM2.stepAux (M.m l₀) v₂ S₂).l, (v₁, (TM2.stepAux (M.m l₀) v₂ S₂).var),
                combineStk S₁ (TM2.stepAux (M.m l₀) v₂ S₂).stk⟩ := by
            change some (TM2.stepAux (liftStmtR M (M.m l₀)) (v₁, v₂) (combineStk S₁ S₂)) = _
            exact congrArg some (stepAux_liftStmtR M (M.m l₀) v₁ v₂ S₁ S₂)
          rw [h1] at h
          change (flip bind (TM2.step (liftBlockR (Γ₁ := Γ₁) (σ₁ := σ₁) M).m))^[n]
            (flip bind (TM2.step (liftBlockR (Γ₁ := Γ₁) (σ₁ := σ₁) M).m)
              (some ⟨some l₀, (v₁, v₂), combineStk S₁ S₂⟩)) = _
          rw [h2]
          rcases hc : TM2.stepAux (M.m l₀) v₂ S₂ with ⟨l₁, v₂'', S₂''⟩
          rw [hc] at h
          exact sim_liftBlockR M v₁ S₁ n l₁ v₂'' S₂'' v₂' S₂' h

lemma run_liftBlockR (M : FinTM2) (v₁ : σ₁) (S₁ : ∀ k, List (Γ₁ k))
    (inp : List (M.Γ M.k₀)) (out : List (M.Γ M.k₁)) (t : ℕ)
    (h : TM2OutputsInTime M inp (some out) t) :
    BlockRun (liftBlockR (Γ₁ := Γ₁) (σ₁ := σ₁) M)
      (v₁, M.initialState) (combineStk S₁ (initList M inp).stk)
      (v₁, M.initialState) (combineStk S₁ (haltList M out).stk) t := by
  exact ⟨h.steps, h.steps_le_m,
    sim_liftBlockR M v₁ S₁ h.steps (some M.main) M.initialState (initList M inp).stk
      M.initialState (haltList M out).stk h.evals_in_steps⟩

/-- Dual lifting: lift any pure block on `(K₁, Γ₁, σ₁)` to `(K₁ ⊕ M.K, ..., σ₁ × M.σ)`,
leaving all `M`-stacks and `M.σ` untouched. -/
def liftStmtL (M : FinTM2) {Λ : Type} :
    TM2.Stmt Γ₁ Λ σ₁ → TM2.Stmt (Sum.elim Γ₁ M.Γ) Λ (σ₁ × M.σ)
  | .push k f q => .push (Sum.inl k) (fun s => f s.1) (liftStmtL M q)
  | .peek k f q => .peek (Sum.inl k) (fun s o => (f s.1 o, s.2)) (liftStmtL M q)
  | .pop k f q => .pop (Sum.inl k) (fun s o => (f s.1 o, s.2)) (liftStmtL M q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftStmtL M q)
  | .branch f q₁ q₂ => .branch (fun s => f s.1) (liftStmtL M q₁) (liftStmtL M q₂)
  | .goto f => .goto (fun s => f s.1)
  | .halt => .halt

lemma stepAux_liftStmtL (M : FinTM2) {Λ : Type} (q : TM2.Stmt Γ₁ Λ σ₁)
    (v₁ : σ₁) (v₂ : M.σ) (S₁ : ∀ k, List (Γ₁ k)) (S₂ : ∀ k, List (M.Γ k)) :
    TM2.stepAux (liftStmtL (Γ₁ := Γ₁) (σ₁ := σ₁) M q) (v₁, v₂) (combineStk S₁ S₂) =
      ⟨(TM2.stepAux q v₁ S₁).l, ((TM2.stepAux q v₁ S₁).var, v₂),
        combineStk (TM2.stepAux q v₁ S₁).stk S₂⟩ := by
  induction q generalizing v₁ S₁ with
  | push k f q ih =>
      exact (congrArg (TM2.stepAux _ _) (update_combineStk_inl S₁ S₂ k (f v₁ :: S₁ k))).trans
        (ih v₁ _)
  | peek k f q ih =>
      exact ih _ S₁
  | pop k f q ih =>
      exact (congrArg (TM2.stepAux _ _) (update_combineStk_inl S₁ S₂ k (S₁ k).tail)).trans
        (ih _ _)
  | load f q ih =>
      simp only [liftStmtL, TM2.stepAux]
      exact ih _ S₁
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [liftStmtL, TM2.stepAux]
      cases f v₁ <;> [exact ih₂ v₁ S₁; exact ih₁ v₁ S₁]
  | goto f => rfl
  | halt => rfl

def liftBlockL (M : FinTM2) (B : Block K₁ Γ₁ σ₁) :
    Block (K₁ ⊕ M.K) (Sum.elim Γ₁ M.Γ) (σ₁ × M.σ) where
  Λ := B.Λ
  ΛFin := B.ΛFin
  entry := B.entry
  m l := liftStmtL M (B.m l)

lemma sim_liftBlockL (M : FinTM2) (B : Block K₁ Γ₁ σ₁) (v₂ : M.σ) (S₂ : ∀ k, List (M.Γ k)) :
    ∀ (n : ℕ) (l : Option B.Λ) (v₁ : σ₁) (S₁ : ∀ k, List (Γ₁ k))
      (v₁' : σ₁) (S₁' : ∀ k, List (Γ₁ k)),
      (flip bind (TM2.step B.m))^[n] (some ⟨l, v₁, S₁⟩) = some ⟨none, v₁', S₁'⟩ →
      (flip bind (TM2.step (liftBlockL M B).m))^[n]
        (some ⟨l, (v₁, v₂), combineStk S₁ S₂⟩) =
        some ⟨none, (v₁', v₂), combineStk S₁' S₂⟩
  | 0, l, v₁, S₁, v₁', S₁', h => by
      injection h with hcfg
      cases hcfg
      rfl
  | n + 1, l, v₁, S₁, v₁', S₁', h => by
      rw [Function.iterate_succ_apply] at h ⊢
      cases l with
      | none =>
          change (flip bind (TM2.step B.m))^[n] none = _ at h
          rw [iter_bind_none] at h
          cases h
      | some l₀ =>
          have h1 : flip bind (TM2.step B.m) (some ⟨some l₀, v₁, S₁⟩) =
              some (TM2.stepAux (B.m l₀) v₁ S₁) := rfl
          have h2 : flip bind (TM2.step (liftBlockL M B).m)
              (some ⟨some l₀, (v₁, v₂), combineStk S₁ S₂⟩) =
              some ⟨(TM2.stepAux (B.m l₀) v₁ S₁).l, ((TM2.stepAux (B.m l₀) v₁ S₁).var, v₂),
                combineStk (TM2.stepAux (B.m l₀) v₁ S₁).stk S₂⟩ := by
            change some (TM2.stepAux (liftStmtL M (B.m l₀)) (v₁, v₂) (combineStk S₁ S₂)) = _
            exact congrArg some (stepAux_liftStmtL M (B.m l₀) v₁ v₂ S₁ S₂)
          rw [h1] at h
          change (flip bind (TM2.step (liftBlockL M B).m))^[n]
            (flip bind (TM2.step (liftBlockL M B).m)
              (some ⟨some l₀, (v₁, v₂), combineStk S₁ S₂⟩)) = _
          rw [h2]
          rcases hc : TM2.stepAux (B.m l₀) v₁ S₁ with ⟨l₁, v₁'', S₁''⟩
          rw [hc] at h
          exact sim_liftBlockL M B v₂ S₂ n l₁ v₁'' S₁'' v₁' S₁' h

lemma run_liftBlockL (M : FinTM2) (B : Block K₁ Γ₁ σ₁)
    (v₁ v₁' : σ₁) (S₁ S₁' : ∀ k, List (Γ₁ k)) (v₂ : M.σ) (S₂ : ∀ k, List (M.Γ k)) (t : ℕ)
    (h : BlockRun B v₁ S₁ v₁' S₁' t) :
    BlockRun (liftBlockL M B) (v₁, v₂) (combineStk S₁ S₂) (v₁', v₂) (combineStk S₁' S₂) t := by
  rcases h with ⟨n, hn, he⟩
  exact ⟨n, hn, sim_liftBlockL M B v₂ S₂ n (some B.entry) v₁ S₁ v₁' S₁' he⟩

end LiftOracle

/-! ## Section 2: Exact Base-12 Arithmetic Coding and Bit-Level Binary Arithmetic -/

section ArithCoding

/-- Value of an LSB-first bit list as a natural number. -/
def natOfBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- Encode `x : ℕ` into `d` LSB-first bits (taking `x mod 2^d`). -/
def bitsOfNatLen : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, x => decide (x % 2 = 1) :: bitsOfNatLen d (x / 2)

lemma length_bitsOfNatLen (d x : ℕ) : (bitsOfNatLen d x).length = d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp [bitsOfNatLen, ih]

lemma natOfBits_bitsOfNatLen : ∀ (d x : ℕ), x < 2 ^ d → natOfBits (bitsOfNatLen d x) = x
  | 0, x, hx => by simp at hx; subst hx; rfl
  | d + 1, x, hx => by
      have hdiv : x / 2 < 2 ^ d := by
        rw [pow_succ'] at hx
        omega
      simp only [bitsOfNatLen, natOfBits, natOfBits_bitsOfNatLen d (x / 2) hdiv, decide_eq_true_eq]
      split_ifs <;> omega

lemma natOfBits_pow2 (d : ℕ) : natOfBits (List.replicate d false ++ [true]) = 2 ^ d := by
  induction d with
  | zero => simp [natOfBits]
  | succ d ih =>
      simp only [List.replicate_succ, List.cons_append, natOfBits, Bool.false_eq_true, ↓reduceIte,
        zero_add, ih]
      ring

/-- Exact arithmetic-coding interval `(lo, len)` of a bitlist inside `[0, 12^u.length)`. -/
def arithInterval : List Bool → ℕ × ℕ
  | [] => (0, 1)
  | false :: us =>
      let p := arithInterval us
      (5 * p.1, 5 * p.2)
  | true :: us =>
      let p := arithInterval us
      (5 * 12 ^ us.length + 7 * p.1, 7 * p.2)

lemma arithInterval_bound : ∀ u : List Bool, (arithInterval u).1 + (arithInterval u).2 ≤ 12 ^ u.length
  | [] => by simp [arithInterval]
  | false :: us => by
      have ih := arithInterval_bound us
      simp only [arithInterval, List.length_cons, pow_succ']
      omega
  | true :: us => by
      have ih := arithInterval_bound us
      simp only [arithInterval, List.length_cons, pow_succ']
      omega

lemma arithInterval_len : ∀ u : List Bool,
    (arithInterval u).2 = 7 ^ (u.count true) * 5 ^ (u.count false)
  | [] => by simp [arithInterval]
  | false :: us => by
      have ih := arithInterval_len us
      simp [arithInterval, ih]
      ring
  | true :: us => by
      have ih := arithInterval_len us
      simp [arithInterval, ih]
      ring

/-- Exact arithmetic decoder producing `k` bits from `(x, den)`. -/
def arithDecLoop : ℕ → ℕ → ℕ → List Bool
  | 0, _, _ => []
  | k + 1, x, den =>
      if 12 * x < 5 * den then
        false :: arithDecLoop k (12 * x) (5 * den)
      else
        true :: arithDecLoop k (12 * x - 5 * den) (7 * den)

lemma arithDecLoop_correct :
    ∀ (u : List Bool) (x den : ℕ),
      den * (arithInterval u).1 ≤ x * 12 ^ u.length →
      x * 12 ^ u.length < den * ((arithInterval u).1 + (arithInterval u).2) →
      arithDecLoop u.length x den = u
  | [], x, den, _, _ => rfl
  | false :: us, x, den, hlo, hhi => by
      have hbd := arithInterval_bound us
      simp only [arithInterval, List.length_cons, pow_succ'] at hlo hhi
      have hlt : 12 * x < 5 * den := by
        have hpos : 0 < 12 ^ us.length := by positivity
        have h1 : (12 * x) * 12 ^ us.length < (5 * den) * 12 ^ us.length := by
          calc (12 * x) * 12 ^ us.length
              = x * (12 * 12 ^ us.length) := by ring
            _ < den * (5 * (arithInterval us).1 + 5 * (arithInterval us).2) := hhi
            _ = (5 * den) * ((arithInterval us).1 + (arithInterval us).2) := by ring
            _ ≤ (5 * den) * 12 ^ us.length := Nat.mul_le_mul_left _ hbd
        exact Nat.lt_of_mul_lt_mul_right h1
      simp only [List.length_cons, arithDecLoop, hlt, ↓reduceIte]
      congr 1
      apply arithDecLoop_correct us (12 * x) (5 * den)
      · linarith
      · linarith
  | true :: us, x, den, hlo, hhi => by
      simp only [arithInterval, List.length_cons, pow_succ'] at hlo hhi
      have hge : 5 * den ≤ 12 * x := by
        have hpos : 0 < 12 ^ us.length := by positivity
        have h1 : (5 * den) * 12 ^ us.length ≤ (12 * x) * 12 ^ us.length := by
          calc (5 * den) * 12 ^ us.length
              = den * (5 * 12 ^ us.length) := by ring
            _ ≤ den * (5 * 12 ^ us.length + 7 * (arithInterval us).1) :=
                Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
            _ ≤ x * (12 * 12 ^ us.length) := hlo
            _ = (12 * x) * 12 ^ us.length := by ring
        exact Nat.le_of_mul_le_mul_right h1 hpos
      have hnotlt : ¬ 12 * x < 5 * den := not_lt.mpr hge
      simp only [List.length_cons, arithDecLoop, hnotlt, ↓reduceIte]
      congr 1
      apply arithDecLoop_correct us (12 * x - 5 * den) (7 * den)
      · have : (12 * x - 5 * den) * 12 ^ us.length + 5 * den * 12 ^ us.length =
            x * (12 * 12 ^ us.length) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hge]; ring
        linarith
      · have : (12 * x - 5 * den) * 12 ^ us.length + 5 * den * 12 ^ us.length =
            x * (12 * 12 ^ us.length) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hge]; ring
        linarith

lemma arith_exists_code (l : ℕ) (u : List Bool) (hlen : u.length = 60 * l)
    (hwt : 35 * l ≤ u.count true) :
    ∃ c : ℕ, c < 2 ^ (59 * l) ∧ arithDecLoop (60 * l) c (2 ^ (59 * l)) = u := by
  have hcf : u.count true + u.count false = 60 * l := by
    have hsum : ∀ xs : List Bool, xs.count true + xs.count false = xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons b bs ih => cases b <;> simp <;> omega
    rw [hsum, hlen]
  have hlen_ge : (7 ^ 35 * 5 ^ 25) ^ l ≤ (arithInterval u).2 := by
    rw [arithInterval_len, mul_pow, ← pow_mul, ← pow_mul]
    have h1 : 35 * l ≤ u.count true := hwt
    have h2 : u.count true ≤ 60 * l := by omega
    have hsplit : 25 * l = (u.count true - 35 * l) + u.count false := by omega
    rw [hsplit, pow_add, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    calc 7 ^ (35 * l) * 5 ^ (u.count true - 35 * l)
        ≤ 7 ^ (35 * l) * 7 ^ (u.count true - 35 * l) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 7 ^ (u.count true) := by rw [← pow_add, Nat.add_sub_of_le h1]
  have hkey : 12 ^ (60 * l) ≤ 2 ^ (59 * l) * (arithInterval u).2 := by
    calc 12 ^ (60 * l)
        = (12 ^ 60) ^ l := by rw [pow_mul]
      _ ≤ (2 ^ 59 * (7 ^ 35 * 5 ^ 25)) ^ l := Nat.pow_le_pow_left (by decide) l
      _ = 2 ^ (59 * l) * (7 ^ 35 * 5 ^ 25) ^ l := by rw [mul_pow, ← pow_mul]
      _ ≤ 2 ^ (59 * l) * (arithInterval u).2 := Nat.mul_le_mul_left _ hlen_ge
  set M := 12 ^ (60 * l) with hM_def
  set N := 2 ^ (59 * l) with hN_def
  have hMpos : 0 < M := by positivity
  set lo := (arithInterval u).1
  set len := (arithInterval u).2
  set c := (N * lo + M - 1) / M
  have hlo_le : N * lo ≤ c * M := by
    have hdiv := Nat.div_add_mod (N * lo + M - 1) M
    have hmod := Nat.mod_lt (N * lo + M - 1) hMpos
    have hmul : M * c = c * M := Nat.mul_comm M c
    have hpos1 : 1 ≤ M := hMpos
    have : N * lo + M - 1 = c * M + (N * lo + M - 1) % M := by rw [← hmul]; exact hdiv.symm
    omega
  have hhi_lt : c * M < N * (lo + len) := by
    have hcm : c * M ≤ N * lo + M - 1 := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le (N * lo + M - 1) M
    have h1 : N * lo + M ≤ N * lo + N * len := Nat.add_le_add_left hkey (N * lo)
    have h2 : N * lo + N * len = N * (lo + len) := (Nat.mul_add N lo len).symm
    omega
  have hc_lt : c < N := by
    have hbd := arithInterval_bound u
    rw [hlen] at hbd
    have hltM : c * M < N * M := lt_of_lt_of_le hhi_lt (Nat.mul_le_mul_left N hbd)
    exact Nat.lt_of_mul_lt_mul_right hltM
  refine ⟨c, hc_lt, ?_⟩
  rw [← hlen]
  apply arithDecLoop_correct u c N
  · rwa [hlen]
  · rwa [hlen]

/-- Bit-level flush of a small carry `carry : ℕ` (used after multiply-by-constant). -/
def flushCarry : ℕ → List Bool
  | 0 => []
  | c + 1 => decide ((c + 1) % 2 = 1) :: flushCarry ((c + 1) / 2)

lemma natOfBits_flushCarry (c : ℕ) : natOfBits (flushCarry c) = c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
      cases c with
      | zero => simp [flushCarry, natOfBits]
      | succ k =>
          have hlt : (k + 1) / 2 < k + 1 := by omega
          simp only [flushCarry, natOfBits, ih ((k + 1) / 2) hlt, decide_eq_true_eq]
          split_ifs <;> omega

lemma length_flushCarry_le_four (c : ℕ) (hc : c < 16) : (flushCarry c).length ≤ 4 := by
  have hstep : ∀ k : ℕ, k > 0 → (flushCarry k).length = 1 + (flushCarry (k / 2)).length := by
    intro k hk; cases k with | zero => omega | succ m => simp [flushCarry]; omega
  have h0 : (flushCarry 0).length = 0 := by simp [flushCarry]
  interval_cases c <;> simp [hstep, h0]

/-- Bit-level multiply-by-constant `C` on an LSB-first bit list with initial carry. -/
def mulConstBits (C : ℕ) : ℕ → List Bool → List Bool
  | carry, [] => flushCarry carry
  | carry, b :: bs =>
      let v := C * (if b then 1 else 0) + carry
      decide (v % 2 = 1) :: mulConstBits C (v / 2) bs

lemma natOfBits_mulConstBits (C : ℕ) :
    ∀ (bs : List Bool) (carry : ℕ), natOfBits (mulConstBits C carry bs) = carry + C * natOfBits bs
  | [], carry => by simp [mulConstBits, natOfBits, natOfBits_flushCarry]
  | b :: bs, carry => by
      simp only [mulConstBits, natOfBits, natOfBits_mulConstBits C bs, decide_eq_true_eq]
      set v := C * (if b then 1 else 0) + carry with hv
      have h1 : (if v % 2 = 1 then 1 else 0) + 2 * (v / 2) = v := by
        split_ifs <;> omega
      linarith [h1, hv]

lemma length_mulConstBits_le (C : ℕ) (hC : C ≤ 12) :
    ∀ (bs : List Bool) (carry : ℕ), carry < 12 → (mulConstBits C carry bs).length ≤ bs.length + 4
  | [], carry, hc => by
      simp only [mulConstBits, List.length_nil, zero_add]
      exact length_flushCarry_le_four carry (by omega)
  | b :: bs, carry, hc => by
      simp only [mulConstBits, List.length_cons]
      have hnext : (C * (if b then 1 else 0) + carry) / 2 < 12 := by
        cases b <;> simp <;> omega
      have ih := length_mulConstBits_le C hC bs _ hnext
      omega

/-- Bit-level comparison `natOfBits xs < natOfBits ys` in one LSB-first pass. -/
def cmpBitsAux : Bool → List Bool → List Bool → Bool
  | acc, [], [] => acc
  | acc, a :: as, [] => cmpBitsAux (if a then false else acc) as []
  | acc, [], b :: bs => cmpBitsAux (if b then true else acc) [] bs
  | acc, a :: as, b :: bs => cmpBitsAux (if a = b then acc else b) as bs

lemma cmpBitsAux_spec :
    ∀ (xs ys : List Bool) (acc : Bool),
      cmpBitsAux acc xs ys =
        (decide (natOfBits xs < natOfBits ys) || (decide (natOfBits xs = natOfBits ys) && acc))
  | [], [], acc => by simp [cmpBitsAux, natOfBits]
  | a :: as, [], acc => by
      simp only [cmpBitsAux, cmpBitsAux_spec as [], natOfBits]
      rcases Nat.eq_zero_or_pos (natOfBits as) with h | h <;> cases a <;> cases acc <;> simp [h, Nat.ne_of_gt]
  | [], b :: bs, acc => by
      simp only [cmpBitsAux, cmpBitsAux_spec [] bs, natOfBits]
      rcases Nat.eq_zero_or_pos (natOfBits bs) with h | h <;> cases b <;> cases acc <;> simp [h]
  | a :: as, b :: bs, acc => by
      simp only [cmpBitsAux, cmpBitsAux_spec as bs, natOfBits]
      cases a <;> cases b <;> cases acc <;> (apply Bool.eq_iff_iff.mpr; simp; try (constructor <;> intro <;> omega))

lemma cmpBits_eq (xs ys : List Bool) :
    cmpBitsAux false xs ys = decide (natOfBits xs < natOfBits ys) := by
  rw [cmpBitsAux_spec]
  simp

/-- Bit-level subtraction `xs - ys` (valid when `natOfBits ys + borrow ≤ natOfBits xs`). -/
def subBitsAux : Bool → List Bool → List Bool → List Bool
  | _, [], [] => []
  | br, a :: as, [] =>
      let d := xor a br
      let br' := (!a) && br
      d :: subBitsAux br' as []
  | br, [], b :: bs =>
      let d := xor b br
      let br' := b || br
      d :: subBitsAux br' [] bs
  | br, a :: as, b :: bs =>
      let d := xor a (xor b br)
      let br' := ((!a) && (b || br)) || (b && br)
      d :: subBitsAux br' as bs

lemma length_subBitsAux :
    ∀ (xs ys : List Bool) (br : Bool), (subBitsAux br xs ys).length = max xs.length ys.length
  | [], [], _ => by simp [subBitsAux]
  | _ :: as, [], br => by simp [subBitsAux, length_subBitsAux as []]
  | [], _ :: bs, br => by simp [subBitsAux, length_subBitsAux [] bs]
  | _ :: as, _ :: bs, br => by simp [subBitsAux, length_subBitsAux as bs]

lemma natOfBits_subBitsAux :
    ∀ (xs ys : List Bool) (br : Bool),
      natOfBits ys + (if br then 1 else 0) ≤ natOfBits xs →
      natOfBits (subBitsAux br xs ys) = natOfBits xs - natOfBits ys - (if br then 1 else 0)
  | [], [], br, h => by
      cases br <;> simp [subBitsAux, natOfBits] at h ⊢
  | a :: as, [], br, h => by
      simp only [subBitsAux, natOfBits] at h ⊢
      cases a <;> cases br <;> simp only [Bool.not_false, Bool.not_true, Bool.and_false,
        Bool.and_true, Bool.xor_false, Bool.xor_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · rw [natOfBits_subBitsAux as [] false (by simp [natOfBits])]; simp [natOfBits]
      · rw [natOfBits_subBitsAux as [] true (by simp [natOfBits]; omega)]; simp [natOfBits]; omega
      · rw [natOfBits_subBitsAux as [] false (by simp [natOfBits])]; simp [natOfBits]
      · rw [natOfBits_subBitsAux as [] false (by simp [natOfBits])]; simp [natOfBits]
  | [], b :: bs, br, h => by
      simp only [subBitsAux, natOfBits] at h ⊢
      have h0 : natOfBits bs = 0 ∧ b = false ∧ br = false := by
        cases b <;> cases br <;> simp at h ⊢; all_goals omega
      rcases h0 with ⟨hbs, rfl, rfl⟩
      simp only [Bool.or_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
      rw [natOfBits_subBitsAux [] bs false (by simp [natOfBits, hbs])]
      simp [natOfBits]
  | a :: as, b :: bs, br, h => by
      simp only [subBitsAux, natOfBits] at h ⊢
      cases a <;> cases b <;> cases br <;> simp only [Bool.not_false, Bool.not_true, Bool.and_false,
        Bool.and_true, Bool.or_false, Bool.or_true, Bool.xor_false, Bool.xor_true,
        Bool.false_eq_true, ↓reduceIte] at h ⊢
      · rw [natOfBits_subBitsAux as bs false (by simp; omega)]; simp; omega
      · rw [natOfBits_subBitsAux as bs true (by simp; omega)]; simp; omega
      · rw [natOfBits_subBitsAux as bs true (by simp; omega)]; simp; omega
      · rw [natOfBits_subBitsAux as bs true (by simp; omega)]; simp; omega
      · rw [natOfBits_subBitsAux as bs false (by simp; omega)]; simp; omega
      · rw [natOfBits_subBitsAux as bs false (by simp; omega)]; simp; omega
      · rw [natOfBits_subBitsAux as bs false (by simp; omega)]; simp; omega
      · rw [natOfBits_subBitsAux as bs true (by simp; omega)]; simp; omega

/-- One bit-level step of the arithmetic decoder on LSB-first `(xs, ds)`. -/
def arithDecBitStep (xs ds : List Bool) : Bool × List Bool × List Bool :=
  let x12 := mulConstBits 12 0 xs
  let d5 := mulConstBits 5 0 ds
  if cmpBitsAux false x12 d5 then
    (false, x12, d5)
  else
    (true, subBitsAux false x12 d5, mulConstBits 7 0 ds)

/-- `k` bit-level steps of the arithmetic decoder on LSB-first `(xs, ds)`. -/
def arithDecBitLoop : ℕ → List Bool → List Bool → List Bool
  | 0, _, _ => []
  | k + 1, xs, ds =>
      let res := arithDecBitStep xs ds
      res.1 :: arithDecBitLoop k res.2.1 res.2.2

lemma arithDecBitLoop_eq :
    ∀ (k : ℕ) (xs ds : List Bool),
      arithDecBitLoop k xs ds = arithDecLoop k (natOfBits xs) (natOfBits ds)
  | 0, _, _ => rfl
  | k + 1, xs, ds => by
      simp only [arithDecBitLoop, arithDecBitStep, arithDecLoop, cmpBits_eq,
        natOfBits_mulConstBits, zero_add]
      by_cases h : 12 * natOfBits xs < 5 * natOfBits ds
      · simp [h, arithDecBitLoop_eq k, natOfBits_mulConstBits]
      · have hle : 5 * natOfBits ds ≤ 12 * natOfBits xs := not_lt.mp h
        have hsub : natOfBits (subBitsAux false (mulConstBits 12 0 xs) (mulConstBits 5 0 ds)) =
            12 * natOfBits xs - 5 * natOfBits ds := by
          rw [natOfBits_subBitsAux _ _ false (by simp [natOfBits_mulConstBits]; exact hle)]
          simp [natOfBits_mulConstBits]
        simp [h, arithDecBitLoop_eq k, hsub, natOfBits_mulConstBits]

end ArithCoding

/-! ## Section 3: Concrete Stack Machine Primitives (Bool Stacks + Finite Registers) -/

section MachinePrimitives

/-- 24 Boolean work stacks for our polytime decoder `F`. -/
abbrev MyK := Fin 24
abbrev MyΓ : MyK → Type := fun _ => Bool

abbrev sIn   : MyK := 0   -- input stack (k₀)
abbrev sOut  : MyK := 1   -- output stack (k₁)
abbrev sW    : MyK := 2   -- parsed w
abbrev sN    : MyK := 3   -- unary n = xs.length
abbrev sM    : MyK := 4   -- unary m = p.eval n
abbrev sL    : MyK := 5   -- unary l = 2*(n+m+2)
abbrev sK    : MyK := 6   -- unary k = 60*l
abbrev sEncX : MyK := 7   -- pre-encoded delimit (bitEncode x)
abbrev sZ    : MyK := 8   -- z (length m)
abbrev sNum  : MyK := 9   -- arithmetic decoder numerator x (LSB-first)
abbrev sDen  : MyK := 10  -- arithmetic decoder denominator den (LSB-first)
abbrev sV    : MyK := 11  -- decoded v bits
abbrev sCurR : MyK := 12  -- current row r_i
abbrev sCurF : MyK := 13  -- current flipped row flip (r_i)
abbrev sOutR : MyK := 14  -- accumulated output rows (reversed)
abbrev sOutB : MyK := 15  -- accumulated output b bits (reversed)
abbrev sCnt  : MyK := 16  -- scratch unary counter 1
abbrev sCnt2 : MyK := 17  -- scratch unary counter 2
abbrev sA    : MyK := 18  -- scratch bit stack A
abbrev sB    : MyK := 19  -- scratch bit stack B
abbrev sC    : MyK := 20  -- scratch bit stack C
abbrev sT1   : MyK := 21  -- general temp stack 1
abbrev sT2   : MyK := 22  -- general temp stack 2
abbrev sT3   : MyK := 23  -- general temp stack 3

/-- Finite register state of our decoder machine. -/
structure MyReg where
  flag  : Bool := false
  bit1  : Bool := false
  bit2  : Bool := false
  bit3  : Bool := false
  sBit  : Bool := false
  tBit  : Bool := false
  r1Bit : Bool := false
  r2Bit : Bool := false
  carry : Fin 16 := 0
  deriving DecidableEq

instance : Inhabited MyReg := ⟨{}⟩

private def myRegEquiv :
    MyReg ≃ Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Fin 16 where
  toFun r := (r.flag, r.bit1, r.bit2, r.bit3, r.sBit, r.tBit, r.r1Bit, r.r2Bit, r.carry)
  invFun t :=
    { flag := t.1, bit1 := t.2.1, bit2 := t.2.2.1, bit3 := t.2.2.2.1,
      sBit := t.2.2.2.2.1, tBit := t.2.2.2.2.2.1, r1Bit := t.2.2.2.2.2.2.1,
      r2Bit := t.2.2.2.2.2.2.2.1, carry := t.2.2.2.2.2.2.2.2 }
  left_inv r := by cases r; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _, _, _⟩; rfl

instance : Fintype MyReg := Fintype.ofEquiv _ myRegEquiv.symm

abbrev MyBlock := Block MyK MyΓ MyReg
abbrev MyStk := ∀ k : MyK, List (MyΓ k)

/-- Empty all bits of stack `k`. -/
def bClear (k : MyK) : MyBlock :=
  Block.whilePeek k (fun r o => { r with flag := o.isSome }) (·.flag)
    (Block.single (.pop k (fun r _ => r) .halt))

lemma run_bClear (k : MyK) (r : MyReg) (S : MyStk) :
    BlockRun (bClear k) r S { r with flag := false } (Function.update S k [])
      (2 * (S k).length + 1) := by
  generalize hxs : S k = xs
  induction xs generalizing S r with
  | nil =>
      have hupd : Function.update S k [] = S := by
        funext j; by_cases h : j = k
        · subst h; simp [hxs]
        · simp [Function.update, h]
      rw [hupd]
      simpa [bClear, hxs] using
        Block.run_whilePeek_false (k := k) (setFlag := fun r o => { r with flag := o.isSome })
          (getFlag := (·.flag)) (body := Block.single (.pop k (fun r _ => r) .halt)) r S
          (by simp [hxs])
  | cons b bs ih =>
      have hbody : BlockRun (Block.single (.pop k (fun r _ => r) .halt))
          { r with flag := true } S { r with flag := true } (Function.update S k bs) 1 := by
        apply Block.run_single
        simp [TM2.stepAux, hxs]
      have hrest := ih { r with flag := true } (Function.update S k bs) (by simp)
      have hupd : Function.update (Function.update S k bs) k [] = Function.update S k [] := by
        simp [Function.update_idem]
      rw [hupd] at hrest
      have hstep := Block.run_whilePeek_step (k := k)
        (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
        (body := Block.single (.pop k (fun r _ => r) .halt)) (v := r) (S := S)
        (by simp [hxs]) (by simpa [hxs] using hbody) (by simpa [bClear] using hrest)
      exact hstep.mono (by simp; omega)

/-- Pop every bit of `src` and push onto `dst` (reversing `src` onto the front of `dst`). -/
def bRevMove (src dst : MyK) : MyBlock :=
  Block.whilePeek src (fun r o => { r with flag := o.isSome }) (·.flag)
    (Block.single (.pop src (fun r o => { r with bit1 := o.getD false }) (.push dst (·.bit1) .halt)))

lemma run_bRevMove {src dst : MyK} (hne : src ≠ dst) (r : MyReg) (S : MyStk) :
    ∃ b1 : Bool,
      BlockRun (bRevMove src dst) r S { r with flag := false, bit1 := b1 }
        (Function.update (Function.update S src []) dst ((S src).reverse ++ S dst))
        (2 * (S src).length + 1) := by
  generalize hxs : S src = xs
  induction xs generalizing S r with
  | nil =>
      refine ⟨r.bit1, ?_⟩
      have hupd : Function.update (Function.update S src []) dst ([] ++ S dst) = S := by
        funext j; by_cases h1 : j = dst
        · subst h1; simp [Function.update, hne]
        · by_cases h2 : j = src
          · subst h2; simp [Function.update, h1, hxs]
          · simp [Function.update, h1, h2]
      rw [List.reverse_nil, hupd]
      simpa [bRevMove, hxs] using
        Block.run_whilePeek_false (k := src) (setFlag := fun r o => { r with flag := o.isSome })
          (getFlag := (·.flag))
          (body := Block.single (.pop src (fun r o => { r with bit1 := o.getD false }) (.push dst (·.bit1) .halt)))
          r S (by simp [hxs])
  | cons b bs ih =>
      let S₁ : MyStk := Function.update (Function.update S src bs) dst (b :: S dst)
      have hbody : BlockRun
          (Block.single (.pop src (fun r o => { r with bit1 := o.getD false }) (.push dst (·.bit1) .halt)))
          { r with flag := true } S { r with flag := true, bit1 := b } S₁ 1 := by
        apply Block.run_single
        simp [TM2.stepAux, hxs, S₁, Function.update_of_ne hne.symm]
      have hS₁src : S₁ src = bs := by simp [S₁, Function.update_of_ne hne]
      have hS₁dst : S₁ dst = b :: S dst := by simp [S₁]
      obtain ⟨b1, hrest⟩ := ih { r with flag := true, bit1 := b } S₁ hS₁src
      have hupd : Function.update (Function.update S₁ src []) dst (bs.reverse ++ S₁ dst) =
          Function.update (Function.update S src []) dst ((b :: bs).reverse ++ S dst) := by
        funext j
        by_cases h1 : j = dst
        · subst h1; simp [hS₁dst, List.reverse_cons]
        · by_cases h2 : j = src
          · subst h2; simp [Function.update, h1]
          · simp [S₁, Function.update, h1, h2]
      rw [hupd] at hrest
      dsimp only [bRevMove] at hrest
      have hstep := Block.run_whilePeek_step (k := src)
        (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
        (body := Block.single (.pop src (fun r o => { r with bit1 := o.getD false }) (.push dst (·.bit1) .halt)))
        (v := r) (S := S) (by simp [hxs]) (by simpa [hxs] using hbody) hrest
      exact ⟨b1, hstep.mono (by simp; omega)⟩

/-- Pop every bit of `src` and push onto BOTH `d1` and `d2`. -/
def bRevCopy (src d1 d2 : MyK) : MyBlock :=
  Block.whilePeek src (fun r o => { r with flag := o.isSome }) (·.flag)
    (Block.single (.pop src (fun r o => { r with bit1 := o.getD false })
      (.push d1 (·.bit1) (.push d2 (·.bit1) .halt))))

lemma run_bRevCopy {src d1 d2 : MyK} (h1 : src ≠ d1) (h2 : src ≠ d2) (h12 : d1 ≠ d2)
    (r : MyReg) (S : MyStk) :
    ∃ b1 : Bool,
      BlockRun (bRevCopy src d1 d2) r S { r with flag := false, bit1 := b1 }
        (Function.update (Function.update (Function.update S src []) d1 ((S src).reverse ++ S d1))
          d2 ((S src).reverse ++ S d2))
        (2 * (S src).length + 1) := by
  generalize hxs : S src = xs
  induction xs generalizing S r with
  | nil =>
      refine ⟨r.bit1, ?_⟩
      have hupd : Function.update (Function.update (Function.update S src []) d1 ([] ++ S d1))
          d2 ([] ++ S d2) = S := by
        funext j
        by_cases hd2 : j = d2
        · subst hd2; simp [Function.update, h2, h12]
        · by_cases hd1 : j = d1
          · subst hd1; simp [Function.update, hd2, h1]
          · by_cases hs : j = src
            · subst hs; simp [Function.update, hd2, hd1, hxs]
            · simp [Function.update, hd2, hd1, hs]
      rw [List.reverse_nil, hupd]
      simpa [bRevCopy, hxs] using
        Block.run_whilePeek_false (k := src) (setFlag := fun r o => { r with flag := o.isSome })
          (getFlag := (·.flag))
          (body := Block.single (.pop src (fun r o => { r with bit1 := o.getD false })
            (.push d1 (·.bit1) (.push d2 (·.bit1) .halt))))
          r S (by simp [hxs])
  | cons b bs ih =>
      let S₁ : MyStk := Function.update (Function.update (Function.update S src bs) d1 (b :: S d1))
        d2 (b :: S d2)
      have hbody : BlockRun
          (Block.single (.pop src (fun r o => { r with bit1 := o.getD false })
            (.push d1 (·.bit1) (.push d2 (·.bit1) .halt))))
          { r with flag := true } S { r with flag := true, bit1 := b } S₁ 1 := by
        apply Block.run_single
        simp [TM2.stepAux, hxs, S₁, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
          Function.update_of_ne h12.symm]
      have hS₁src : S₁ src = bs := by simp [S₁, Function.update_of_ne h1, Function.update_of_ne h2]
      have hS₁d1 : S₁ d1 = b :: S d1 := by simp [S₁, Function.update_of_ne h12]
      have hS₁d2 : S₁ d2 = b :: S d2 := by simp [S₁]
      obtain ⟨b1, hrest⟩ := ih { r with flag := true, bit1 := b } S₁ hS₁src
      have hupd :
          Function.update (Function.update (Function.update S₁ src []) d1 (bs.reverse ++ S₁ d1))
            d2 (bs.reverse ++ S₁ d2) =
          Function.update (Function.update (Function.update S src []) d1 ((b :: bs).reverse ++ S d1))
            d2 ((b :: bs).reverse ++ S d2) := by
        funext j
        by_cases hd2 : j = d2
        · subst hd2; simp [hS₁d2, List.reverse_cons]
        · by_cases hd1 : j = d1
          · subst hd1; simp [Function.update, hd2, hS₁d1, List.reverse_cons]
          · by_cases hs : j = src
            · subst hs; simp [Function.update, hd2, hd1]
            · simp [S₁, Function.update, hd2, hd1, hs]
      rw [hupd] at hrest
      dsimp only [bRevCopy] at hrest
      have hstep := Block.run_whilePeek_step (k := src)
        (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
        (body := Block.single (.pop src (fun r o => { r with bit1 := o.getD false })
          (.push d1 (·.bit1) (.push d2 (·.bit1) .halt))))
        (v := r) (S := S) (by simp [hxs]) (by simpa [hxs] using hbody) hrest
      exact ⟨b1, hstep.mono (by simp; omega)⟩

/-- Forward non-destructive prepend-copy: `dst ↦ S src ++ S dst`, preserving `src`, using empty `t1, t2`. -/
def bCopy (src dst t1 t2 : MyK) : MyBlock :=
  (bRevCopy src t1 t2).seq ((bRevMove t1 src).seq (bRevMove t2 dst))

lemma run_bCopy {src dst t1 t2 : MyK}
    (hsd : src ≠ dst) (hst1 : src ≠ t1) (hst2 : src ≠ t2)
    (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2) (ht12 : t1 ≠ t2)
    (r : MyReg) (S : MyStk) (ht1 : S t1 = []) (ht2 : S t2 = []) :
    ∃ b1 : Bool,
      BlockRun (bCopy src dst t1 t2) r S { r with flag := false, bit1 := b1 }
        (Function.update S dst (S src ++ S dst))
        (6 * (S src).length + 3) := by
  obtain ⟨b1, h1⟩ := run_bRevCopy hst1 hst2 ht12 r S
  let S₁ := Function.update (Function.update (Function.update S src []) t1 ((S src).reverse ++ S t1))
    t2 ((S src).reverse ++ S t2)
  have hS₁t1 : S₁ t1 = (S src).reverse := by simp [S₁, ht1, Function.update_of_ne ht12]
  have hS₁t2 : S₁ t2 = (S src).reverse := by simp [S₁, ht2]
  have hS₁src : S₁ src = [] := by simp [S₁, Function.update_of_ne hst1, Function.update_of_ne hst2]
  obtain ⟨b2, h2⟩ := run_bRevMove hst1.symm { r with flag := false, bit1 := b1 } S₁
  let S₂ := Function.update (Function.update S₁ t1 []) src ((S₁ t1).reverse ++ S₁ src)
  have hS₂t2 : S₂ t2 = (S src).reverse := by
    simp [S₂, Function.update_of_ne hst2.symm, Function.update_of_ne ht12.symm, hS₁t2]
  obtain ⟨b3, h3⟩ := run_bRevMove hdt2.symm { r with flag := false, bit1 := b2 } S₂
  have hfinal : Function.update (Function.update S₂ t2 []) dst ((S₂ t2).reverse ++ S₂ dst) =
      Function.update S dst (S src ++ S dst) := by
    funext j
    by_cases hjd : j = dst
    · rw [hjd]
      have hS₂d : S₂ dst = S dst := by
        simp [S₂, S₁, Function.update_of_ne hsd.symm, Function.update_of_ne hdt1,
          Function.update_of_ne hdt2]
      simp [hS₂t2, hS₂d]
    · by_cases hjt2 : j = t2
      · rw [hjt2]; simp [Function.update, hdt2.symm, ht2]
      · by_cases hjs : j = src
        · rw [hjs]; simp [S₂, Function.update, hsd, hst2, hS₁t1, hS₁src]
        · by_cases hjt1 : j = t1
          · rw [hjt1]; simp [S₂, Function.update, hdt1.symm, ht12, hst1.symm, ht1]
          · simp [S₂, S₁, Function.update, hjd, hjt2, hjs, hjt1]
  rw [hfinal] at h3
  have htot := h1.seq (h2.seq h3)
  refine ⟨b3, htot.mono ?_⟩
  simp only [hS₁t1, hS₂t2, List.length_reverse]
  omega

/-- Push `c` copies of `false` onto stack `k`. -/
def bPushFalse (k : MyK) : ℕ → MyBlock
  | 0 => Block.single .halt
  | c + 1 => (Block.single (.push k (fun _ => false) .halt)).seq (bPushFalse k c)

lemma run_bPushFalse (k : MyK) :
    ∀ (c : ℕ) (r : MyReg) (S : MyStk),
      BlockRun (bPushFalse k c) r S r (Function.update S k (List.replicate c false ++ S k)) (c + 1)
  | 0, r, S => by
      have hupd : Function.update S k ([] ++ S k) = S := by
        funext j; by_cases h : j = k
        · rw [h]; simp [Function.update]
        · simp [Function.update, h]
      rw [List.replicate_zero, hupd]
      exact Block.run_single .halt r S r S rfl
  | c + 1, r, S => by
      have h1 : BlockRun (Block.single (.push k (fun _ => false) .halt)) r S r
          (Function.update S k (false :: S k)) 1 := Block.run_single _ r S r _ rfl
      have h2 := run_bPushFalse k c r (Function.update S k (false :: S k))
      have hupd : Function.update (Function.update S k (false :: S k)) k
          (List.replicate c false ++ (Function.update S k (false :: S k)) k) =
          Function.update S k (List.replicate (c + 1) false ++ S k) := by
        funext j; by_cases h : j = k
        · subst h
          simp [Function.update, List.replicate_succ', List.append_assoc]
        · simp [Function.update, h]
      rw [hupd] at h2
      exact (h1.seq h2).mono (by omega)

/-- Pop `|cnt|` items from `cnt`, moving `|cnt|` bits (padded with `false` if `src` ends)
from `src` onto `dst` in reverse order. -/
def bMoveN (cnt src dst : MyK) : MyBlock :=
  Block.whilePeek cnt (fun r o => { r with flag := o.isSome }) (·.flag)
    (Block.single (.pop cnt (fun r _ => r)
      (.pop src (fun r o => { r with bit1 := o.getD false })
        (.push dst (·.bit1) .halt))))

/-- Helper: take `n` elements of `xs`, right-padded with `false` to exact length `n`. -/
def takePad : ℕ → List Bool → List Bool
  | 0, _ => []
  | n + 1, [] => false :: takePad n []
  | n + 1, b :: bs => b :: takePad n bs

lemma length_takePad (n : ℕ) (xs : List Bool) : (takePad n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> simp [takePad, ih]

lemma takePad_eq_take {n : ℕ} {xs : List Bool} (h : n ≤ xs.length) :
    takePad n xs = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => simp at h
      | cons b bs => simp [takePad, ih (by simp at h; omega)]

lemma run_bMoveN {cnt src dst : MyK} (hcs : cnt ≠ src) (hcd : cnt ≠ dst) (hsd : src ≠ dst)
    (r : MyReg) (S : MyStk) :
    ∃ b1 : Bool,
      BlockRun (bMoveN cnt src dst) r S { r with flag := false, bit1 := b1 }
        (Function.update (Function.update (Function.update S cnt []) src ((S src).drop (S cnt).length))
          dst ((takePad (S cnt).length (S src)).reverse ++ S dst))
        (2 * (S cnt).length + 1) := by
  generalize hc : S cnt = cs
  induction cs generalizing S r with
  | nil =>
      refine ⟨r.bit1, ?_⟩
      have hupd : Function.update (Function.update (Function.update S cnt []) src ((S src).drop 0))
          dst ((takePad 0 (S src)).reverse ++ S dst) = S := by
        funext j
        by_cases h1 : j = dst
        · subst h1; simp [Function.update, takePad, hcd, hsd]
        · by_cases h2 : j = src
          · subst h2; simp [Function.update, h1, hcs]
          · by_cases h3 : j = cnt
            · subst h3; simp [Function.update, h1, h2, hc]
            · simp [Function.update, h1, h2, h3]
      simp only [List.length_nil]
      rw [hupd]
      simpa [bMoveN, hc] using
        Block.run_whilePeek_false (k := cnt) (setFlag := fun r o => { r with flag := o.isSome })
          (getFlag := (·.flag))
          (body := Block.single (.pop cnt (fun r _ => r)
            (.pop src (fun r o => { r with bit1 := o.getD false })
              (.push dst (·.bit1) .halt))))
          r S (by simp [hc])
  | cons _ cs ih =>
      let b0 := (S src).headD false
      let S₁ : MyStk := Function.update (Function.update (Function.update S cnt cs)
        src (S src).tail) dst (b0 :: S dst)
      have hbody : BlockRun
          (Block.single (.pop cnt (fun r _ => r)
            (.pop src (fun r o => { r with bit1 := o.getD false })
              (.push dst (·.bit1) .halt))))
          { r with flag := true } S { r with flag := true, bit1 := b0 } S₁ 1 := by
        apply Block.run_single
        have hhd : (S src).head?.getD false = b0 := by cases h : S src <;> simp [b0, h]
        simp [TM2.stepAux, hc, S₁, Function.update_of_ne hcs.symm, Function.update_of_ne hcd.symm,
          Function.update_of_ne hsd.symm, hhd]
      have hS₁cnt : S₁ cnt = cs := by simp [S₁, Function.update_of_ne hcs, Function.update_of_ne hcd]
      have hS₁src : S₁ src = (S src).tail := by simp [S₁, Function.update_of_ne hsd]
      have hS₁dst : S₁ dst = b0 :: S dst := by simp [S₁]
      obtain ⟨b1, hrest⟩ := ih { r with flag := true, bit1 := b0 } S₁ hS₁cnt
      have hdrop : (S src).tail.drop cs.length = (S src).drop (cs.length + 1) := by
        cases S src <;> simp
      have hpad : (takePad cs.length (S src).tail).reverse ++ (b0 :: S dst) =
          (takePad (cs.length + 1) (S src)).reverse ++ S dst := by
        cases hss : S src with
        | nil => simp [b0, hss, takePad, List.reverse_cons]
        | cons x xs => simp [b0, hss, takePad, List.reverse_cons]
      have hupd :
          Function.update (Function.update (Function.update S₁ cnt []) src ((S₁ src).drop cs.length))
            dst ((takePad cs.length (S₁ src)).reverse ++ S₁ dst) =
          Function.update (Function.update (Function.update S cnt []) src ((S src).drop (cs.length + 1)))
            dst ((takePad (cs.length + 1) (S src)).reverse ++ S dst) := by
        funext j
        by_cases h1 : j = dst
        · subst h1; simp [hS₁src, hS₁dst, hpad]
        · by_cases h2 : j = src
          · subst h2; simp [Function.update, h1, hS₁src, hdrop]
          · by_cases h3 : j = cnt
            · subst h3; simp [Function.update, h1, h2]
            · simp [S₁, Function.update, h1, h2, h3]
      rw [hupd] at hrest
      have hstep := Block.run_whilePeek_step (k := cnt)
        (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
        (body := Block.single (.pop cnt (fun r _ => r)
          (.pop src (fun r o => { r with bit1 := o.getD false })
            (.push dst (·.bit1) .halt))))
        (v := r) (S := S) (by simp [hc]) (by simpa [hc] using hbody) (by simpa [bMoveN] using hrest)
      exact ⟨b1, hstep.mono (by simp; omega)⟩

/-- Push `|cnt|` copies of `false` onto `dst`, emptying `cnt`. -/
def bPushFalseN (cnt dst : MyK) : MyBlock :=
  Block.whilePeek cnt (fun r o => { r with flag := o.isSome }) (·.flag)
    (Block.single (.pop cnt (fun r _ => r) (.push dst (fun _ => false) .halt)))

lemma run_bPushFalseN {cnt dst : MyK} (hne : cnt ≠ dst) (r : MyReg) (S : MyStk) :
    BlockRun (bPushFalseN cnt dst) r S { r with flag := false }
      (Function.update (Function.update S cnt []) dst (List.replicate (S cnt).length false ++ S dst))
      (2 * (S cnt).length + 1) := by
  generalize hc : S cnt = cs
  induction cs generalizing S r with
  | nil =>
      have hupd : Function.update (Function.update S cnt []) dst ([] ++ S dst) = S := by
        funext j; by_cases h1 : j = dst
        · subst h1; simp [Function.update, hne]
        · by_cases h2 : j = cnt
          · subst h2; simp [Function.update, h1, hc]
          · simp [Function.update, h1, h2]
      simp only [List.length_nil, List.replicate_zero]
      rw [hupd]
      simpa [bPushFalseN, hc] using
        Block.run_whilePeek_false (k := cnt) (setFlag := fun r o => { r with flag := o.isSome })
          (getFlag := (·.flag))
          (body := Block.single (.pop cnt (fun r _ => r) (.push dst (fun _ => false) .halt)))
          r S (by simp [hc])
  | cons _ cs ih =>
      let S₁ : MyStk := Function.update (Function.update S cnt cs) dst (false :: S dst)
      have hbody : BlockRun
          (Block.single (.pop cnt (fun r _ => r) (.push dst (fun _ => false) .halt)))
          { r with flag := true } S { r with flag := true } S₁ 1 := by
        apply Block.run_single
        simp [TM2.stepAux, hc, S₁, Function.update_of_ne hne.symm]
      have hS₁cnt : S₁ cnt = cs := by simp [S₁, Function.update_of_ne hne]
      have hS₁dst : S₁ dst = false :: S dst := by simp [S₁]
      have hrest := ih { r with flag := true } S₁ hS₁cnt
      have hupd : Function.update (Function.update S₁ cnt []) dst (List.replicate cs.length false ++ S₁ dst) =
          Function.update (Function.update S cnt []) dst (List.replicate (cs.length + 1) false ++ S dst) := by
        funext j
        by_cases h1 : j = dst
        · subst h1; simp [hS₁dst, List.replicate_succ', List.append_assoc]
        · by_cases h2 : j = cnt
          · subst h2; simp [Function.update, h1]
          · simp [S₁, Function.update, h1, h2]
      rw [hupd] at hrest
      have hstep := Block.run_whilePeek_step (k := cnt)
        (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
        (body := Block.single (.pop cnt (fun r _ => r) (.push dst (fun _ => false) .halt)))
        (v := r) (S := S) (by simp [hc]) (by simpa [hc] using hbody) (by simpa [bPushFalseN] using hrest)
      exact hstep.mono (by simp; omega)

/-- Unary addition: appends `|src|` `false`s onto `dst`, preserving `src`, with empty `t1, t2`. -/
def bAddUnary (src dst t1 t2 : MyK) : MyBlock :=
  (bCopy src t1 t2 sT3).seq (bPushFalseN t1 dst)

/-- Actually even simpler: `bCopy src dst t1 t2` ALREADY prepends `S src` (length `|src|`) onto `dst`!
For unary counters (where only `.length` matters!), `bCopy` IS unary addition!
Let's define `bMulUnary` using `bCopy`! -/
def bMulUnary (a b dst cnt t1 t2 : MyK) : MyBlock :=
  (bCopy a cnt t1 t2).seq
    (Block.whilePeek cnt (fun r o => { r with flag := o.isSome }) (·.flag)
      ((Block.single (.pop cnt (fun r _ => r) .halt)).seq (bCopy b dst t1 t2)))

lemma run_bMulUnary {a b dst cnt t1 t2 : MyK}
    (hab : a ≠ b) (had : a ≠ dst) (hac : a ≠ cnt) (hat1 : a ≠ t1) (hat2 : a ≠ t2)
    (hbd : b ≠ dst) (hbc : b ≠ cnt) (hbt1 : b ≠ t1) (hbt2 : b ≠ t2)
    (hdc : dst ≠ cnt) (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2)
    (hct1 : cnt ≠ t1) (hct2 : cnt ≠ t2) (ht12 : t1 ≠ t2)
    (r : MyReg) (S : MyStk)
    (hcnt : S cnt = []) (ht1 : S t1 = []) (ht2 : S t2 = []) :
    ∃ (b1 : Bool) (ys : List Bool),
      ys.length = (S a).length * (S b).length + (S dst).length ∧
      BlockRun (bMulUnary a b dst cnt t1 t2) r S { r with flag := false, bit1 := b1 }
        (Function.update S dst ys)
        (6 * (S a).length + 3 + (S a).length * (6 * (S b).length + 5) + 1) := by
  obtain ⟨b0, hcopyA⟩ := run_bCopy hac hat1 hat2 hct1 hct2 ht12 r S ht1 ht2
  let S₀ := Function.update S cnt (S a ++ S cnt)
  have hloop : ∀ (cs : List Bool) (r0 : MyReg) (T : MyStk),
      T cnt = cs → T t1 = [] → T t2 = [] →
      ∃ (b1 : Bool) (ys : List Bool),
        ys.length = cs.length * (T b).length + (T dst).length ∧
        BlockRun
          (Block.whilePeek cnt (fun r o => { r with flag := o.isSome }) (·.flag)
            ((Block.single (.pop cnt (fun r _ => r) .halt)).seq (bCopy b dst t1 t2)))
          r0 T { r0 with flag := false, bit1 := b1 }
          (Function.update (Function.update T cnt []) dst ys)
          (cs.length * (6 * (T b).length + 5) + 1) := by
    intro cs
    induction cs with
    | nil =>
        intro r0 T hTc hTt1 hTt2
        refine ⟨r0.bit1, T dst, by simp, ?_⟩
        have hupd : Function.update (Function.update T cnt []) dst (T dst) = T := by
          funext j
          by_cases h1 : j = dst
          · subst h1; simp [Function.update]
          · by_cases h2 : j = cnt
            · subst h2; simp [Function.update, h1, hTc]
            · simp [Function.update, h1, h2]
        rw [hupd]
        simpa [hTc] using Block.run_whilePeek_false (k := cnt)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := (Block.single (.pop cnt (fun r _ => r) .halt)).seq (bCopy b dst t1 t2))
          r0 T (by simp [hTc])
    | cons _ cs ih =>
        intro r0 T hTc hTt1 hTt2
        let T₁ := Function.update T cnt cs
        have hpop : BlockRun (Block.single (.pop cnt (fun r _ => r) .halt))
            { r0 with flag := true } T { r0 with flag := true } T₁ 1 := by
          apply Block.run_single; simp [TM2.stepAux, hTc, T₁]
        have hT₁t1 : T₁ t1 = [] := by simp [T₁, Function.update_of_ne hct1.symm, hTt1]
        have hT₁t2 : T₁ t2 = [] := by simp [T₁, Function.update_of_ne hct2.symm, hTt2]
        have hT₁b : T₁ b = T b := by simp [T₁, Function.update_of_ne hbc]
        have hT₁d : T₁ dst = T dst := by simp [T₁, Function.update_of_ne hdc]
        obtain ⟨b1, hcopyB⟩ := run_bCopy hbd hbt1 hbt2 hdt1 hdt2 ht12 { r0 with flag := true } T₁ hT₁t1 hT₁t2
        let T₂ := Function.update T₁ dst (T₁ b ++ T₁ dst)
        have hT₂c : T₂ cnt = cs := by simp [T₂, T₁, Function.update_of_ne hdc.symm]
        have hT₂t1 : T₂ t1 = [] := by simp [T₂, Function.update_of_ne hdt1.symm, hT₁t1]
        have hT₂t2 : T₂ t2 = [] := by simp [T₂, Function.update_of_ne hdt2.symm, hT₁t2]
        have hT₂b : T₂ b = T b := by simp [T₂, Function.update_of_ne hbd, hT₁b]
        have hT₂d : T₂ dst = T b ++ T dst := by simp [T₂, hT₁b, hT₁d]
        obtain ⟨b2, ys, hylen, hrest⟩ := ih { r0 with flag := false, bit1 := b1 } T₂ hT₂c hT₂t1 hT₂t2
        have hupd : Function.update (Function.update T₂ cnt []) dst ys =
            Function.update (Function.update T cnt []) dst ys := by
          funext j
          by_cases h1 : j = dst
          · subst h1; simp [Function.update]
          · by_cases h2 : j = cnt
            · subst h2; simp [Function.update, h1]
            · simp [T₂, T₁, Function.update, h1, h2]
        rw [hupd] at hrest
        have hstep := Block.run_whilePeek_step (k := cnt)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := (Block.single (.pop cnt (fun r _ => r) .halt)).seq (bCopy b dst t1 t2))
          (v := r0) (S := T) (by simp [hTc]) (by simpa [hTc] using hpop.seq hcopyB) hrest
        refine ⟨b2, ys, ?_, hstep.mono ?_⟩
        · rw [hylen, hT₂b, hT₂d, List.length_append, List.length_cons]
          ring
        · simp only [hT₁b, hT₂b, List.length_cons]
          ring_nf; omega
  have hS₀c : S₀ cnt = S a := by simp [S₀, hcnt]
  have hS₀t1 : S₀ t1 = [] := by simp [S₀, Function.update_of_ne hct1.symm, ht1]
  have hS₀t2 : S₀ t2 = [] := by simp [S₀, Function.update_of_ne hct2.symm, ht2]
  have hS₀b : S₀ b = S b := by simp [S₀, Function.update_of_ne hbc]
  have hS₀d : S₀ dst = S dst := by simp [S₀, Function.update_of_ne hdc]
  obtain ⟨b1, ys, hylen, h2⟩ := hloop (S a) { r with flag := false, bit1 := b0 } S₀ hS₀c hS₀t1 hS₀t2
  have hupd : Function.update (Function.update S₀ cnt []) dst ys = Function.update S dst ys := by
    funext j
    by_cases h1 : j = dst
    · subst h1; simp [Function.update]
    · by_cases h2 : j = cnt
      · subst h2; simp [Function.update, h1, hcnt]
      · simp [S₀, Function.update, h1, h2]
  rw [hupd] at h2
  refine ⟨b1, ys, ?_, (hcopyA.seq h2).mono ?_⟩
  · rwa [hS₀b, hS₀d] at hylen
  · rw [hS₀b]; omega

/-- Unary Horner polynomial evaluation: computes `sM` with `(S' sM).length = evalHorner cs (S sN).length`,
preserving `sN` and keeping `sCnt, sT1, sT2, sT3` empty. -/
def evalHorner : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, n => c + n * evalHorner cs n

lemma evalHorner_eq_eval (p : Polynomial ℕ) (n : ℕ) :
    evalHorner ((List.range (p.natDegree + 1)).map p.coeff) n = p.eval n := by
  have hgen : ∀ (d : ℕ) (q : Polynomial ℕ), q.natDegree ≤ d →
      evalHorner ((List.range (d + 1)).map q.coeff) n = q.eval n := by
    intro d
    induction d with
    | zero =>
        intro q hq
        simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
          evalHorner, mul_zero, add_zero]
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hq), Polynomial.eval_C,
          Polynomial.coeff_C_zero]
    | succ d ih =>
        intro q hq
        have hrange : List.range (d + 2) = 0 :: (List.range (d + 1)).map Nat.succ := by
          rw [List.range_succ_eq_map]
        rw [hrange, List.map_cons, List.map_map, evalHorner]
        have hdiv := Polynomial.divX_mul_X_add q
        have hdeg : q.divX.natDegree ≤ d := by
          by_cases h0 : q.divX = 0
          · simp [h0]
          · have := Polynomial.natDegree_divX_eq_natDegree_tsub_one (p := q)
            omega
        have hcoeff : (fun x => q.coeff (Nat.succ x)) = q.divX.coeff := by
          funext x; exact (Polynomial.coeff_divX (p := q) (n := x)).symm
        rw [show (q.coeff ∘ Nat.succ) = q.divX.coeff from hcoeff, ih q.divX hdeg]
        have hev := congrArg (Polynomial.eval n) hdiv
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hev
        linarith
  exact hgen p.natDegree p le_rfl

/-- Horner TM2 block computing `sM` of length `evalHorner cs |sN|`. -/
def bEvalHorner : List ℕ → MyBlock
  | [] => bClear sM
  | c :: cs =>
      (bEvalHorner cs).seq <|
        (bMulUnary sN sM sT3 sCnt sT1 sT2).seq <|
          (bClear sM).seq <|
            (bRevMove sT3 sM).seq (bPushFalse sM c)

/-- Polynomial corresponding to Horner coefficient list `cs`. -/
noncomputable def polyOfList : List ℕ → Polynomial ℕ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyOfList cs

lemma evalHorner_eq_polyOfList (cs : List ℕ) (n : ℕ) :
    evalHorner cs n = (polyOfList cs).eval n := by
  induction cs with
  | nil => simp [evalHorner, polyOfList]
  | cons c cs ih =>
      simp [evalHorner, polyOfList, ih]

/-- Polynomial time bound for `bEvalHorner cs` as a `Polynomial ℕ` in `n = |sN|`. -/
noncomputable def polyEvalHorner : List ℕ → Polynomial ℕ
  | [] => 1
  | c :: cs =>
      polyEvalHorner cs + Polynomial.C 8 * Polynomial.X * polyOfList cs +
        Polynomial.C 11 * Polynomial.X + Polynomial.C 2 * polyOfList cs +
        Polynomial.C (c + 8)

lemma run_bEvalHorner (cs : List ℕ) :
    ∀ (r : MyReg) (S : MyStk),
      S sM = [] → S sCnt = [] → S sT1 = [] → S sT2 = [] → S sT3 = [] →
      ∃ (b1 : Bool) (ys : List Bool),
        ys.length = evalHorner cs (S sN).length ∧
        BlockRun (bEvalHorner cs) r S { r with flag := false, bit1 := b1 }
          (Function.update S sM ys) ((polyEvalHorner cs).eval (S sN).length) := by
  induction cs with
  | nil =>
      intro r S hsM _ _ _ _
      refine ⟨r.bit1, [], rfl, ?_⟩
      simpa [bEvalHorner, polyEvalHorner, hsM] using run_bClear sM r S
  | cons c cs ih =>
      intro r S hsM hsCnt hsT1 hsT2 hsT3
      obtain ⟨b0, ys0, hylen0, h0⟩ := ih r S hsM hsCnt hsT1 hsT2 hsT3
      let S₁ := Function.update S sM ys0
      have hS₁N : S₁ sN = S sN := Function.update_of_ne (by decide) _ _
      have hS₁M : S₁ sM = ys0 := by simp [S₁]
      have hS₁Cnt : S₁ sCnt = [] := by dsimp only [S₁]; rw [Function.update_of_ne (by decide)]; exact hsCnt
      have hS₁T1 : S₁ sT1 = [] := by dsimp only [S₁]; rw [Function.update_of_ne (by decide)]; exact hsT1
      have hS₁T2 : S₁ sT2 = [] := by dsimp only [S₁]; rw [Function.update_of_ne (by decide)]; exact hsT2
      have hS₁T3 : S₁ sT3 = [] := by dsimp only [S₁]; rw [Function.update_of_ne (by decide)]; exact hsT3
      obtain ⟨b1, ys1, hylen1, h1⟩ := run_bMulUnary (a := sN) (b := sM) (dst := sT3)
        (cnt := sCnt) (t1 := sT1) (t2 := sT2)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        { r with flag := false, bit1 := b0 } S₁ hS₁Cnt hS₁T1 hS₁T2
      let S₂ := Function.update S₁ sT3 ys1
      have hS₂M : S₂ sM = ys0 := by dsimp only [S₂]; rw [Function.update_of_ne (by decide)]; exact hS₁M
      have h2 := run_bClear sM { r with flag := false, bit1 := b1 } S₂
      let S₃ := Function.update S₂ sM []
      have hS₃T3 : S₃ sT3 = ys1 := by dsimp only [S₃]; rw [Function.update_of_ne (by decide)]; simp [S₂]
      have hS₃M : S₃ sM = [] := by simp [S₃]
      obtain ⟨b2, h3⟩ := run_bRevMove (src := sT3) (dst := sM) (by decide)
        { r with flag := false, bit1 := b1 } S₃
      let S₄ := Function.update (Function.update S₃ sT3 []) sM ((S₃ sT3).reverse ++ S₃ sM)
      have h4 := run_bPushFalse sM c { r with flag := false, bit1 := b2 } S₄
      have hfinal : Function.update S₄ sM (List.replicate c false ++ S₄ sM) =
          Function.update S sM (List.replicate c false ++ ys1.reverse) := by
        funext j
        by_cases hM : j = sM
        · rw [hM]; simp [S₄, hS₃T3, hS₃M]
        · by_cases hT3 : j = sT3
          · rw [hT3]; simp [S₄, Function.update, hsT3, (by decide : sT3 ≠ sM)]
          · simp [S₄, S₃, S₂, S₁, Function.update, hM, hT3]
      rw [hfinal] at h4
      have htot := h0.seq (h1.seq (h2.seq (h3.seq h4)))
      refine ⟨b2, List.replicate c false ++ ys1.reverse, ?_, htot.mono ?_⟩
      · simp only [List.length_append, List.length_replicate, List.length_reverse, hylen1,
          hS₁N, hS₁M, hS₁T3, List.length_nil, add_zero, hylen0, evalHorner]
      · simp only [hS₁N, hS₁M, hS₂M, hS₃T3, hylen1, hS₁T3, List.length_nil, add_zero, hylen0,
          polyEvalHorner, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, evalHorner_eq_polyOfList]
        ring_nf
        omega

/-- Copy `src` onto `dst` `c` times (for scaling unary counters by a constant `c`). -/
def bScaleCopy (c : ℕ) (src dst t1 t2 : MyK) : MyBlock :=
  match c with
  | 0 => Block.single (.load (fun r => { r with flag := false }) .halt)
  | c + 1 => (bCopy src dst t1 t2).seq (bScaleCopy c src dst t1 t2)

lemma run_bScaleCopy (c : ℕ) {src dst t1 t2 : MyK}
    (hsd : src ≠ dst) (hst1 : src ≠ t1) (hst2 : src ≠ t2)
    (hdt1 : dst ≠ t1) (hdt2 : dst ≠ t2) (ht12 : t1 ≠ t2) :
    ∀ (r : MyReg) (S : MyStk), S t1 = [] → S t2 = [] →
      ∃ (b1 : Bool) (ys : List Bool),
        ys.length = c * (S src).length + (S dst).length ∧
        BlockRun (bScaleCopy c src dst t1 t2) r S { r with flag := false, bit1 := b1 }
          (Function.update S dst ys) (c * (6 * (S src).length + 3) + 1) := by
  induction c with
  | zero =>
      intro r S _ _
      refine ⟨r.bit1, S dst, by simp, ?_⟩
      have hupd : Function.update S dst (S dst) = S := by
        funext j; by_cases h : j = dst
        · rw [h]; simp [Function.update]
        · simp [Function.update, h]
      rw [hupd]
      simpa [bScaleCopy] using
        Block.run_single (.load (fun r => { r with flag := false }) .halt)
          r S { r with flag := false } S rfl
  | succ c ih =>
      intro r S ht1 ht2
      obtain ⟨b0, h1⟩ := run_bCopy hsd hst1 hst2 hdt1 hdt2 ht12 r S ht1 ht2
      let S₁ := Function.update S dst (S src ++ S dst)
      have hS₁t1 : S₁ t1 = [] := by simp [S₁, Function.update_of_ne hdt1.symm, ht1]
      have hS₁t2 : S₁ t2 = [] := by simp [S₁, Function.update_of_ne hdt2.symm, ht2]
      have hS₁src : S₁ src = S src := by simp [S₁, Function.update_of_ne hsd]
      have hS₁dst : S₁ dst = S src ++ S dst := by simp [S₁]
      obtain ⟨b1, ys, hylen, h2⟩ := ih { r with flag := false, bit1 := b0 } S₁ hS₁t1 hS₁t2
      have hupd : Function.update S₁ dst ys = Function.update S dst ys := by
        simp [S₁, Function.update_idem]
      rw [hupd] at h2
      refine ⟨b1, ys, ?_, (h1.seq h2).mono ?_⟩
      · rw [hylen, hS₁src, hS₁dst, List.length_append]
        ring
      · rw [hS₁src]; ring_nf; omega

end MachinePrimitives

/-! ## Section 3b: BitstringEncoding Parsing/Emitting, Binary Arithmetic, and XOR Blocks -/

section ConcreteBlocks

lemma bitEncode_listBool (l : List Bool) :
    BitstringEncoding.bitEncode l = (l.map fun b : Bool => [true, b, false]).flatten := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      change BitstringEncoding.delimit [b] ++ BitstringEncoding.bitEncode bs = _
      rw [ih]
      rfl

lemma delimit_bitEncode_listBool (xs rest : List Bool) :
    BitstringEncoding.delimit (BitstringEncoding.bitEncode xs) ++ rest =
      (xs.map fun b : Bool => [true, true, true, b, true, false]).flatten ++ (false :: rest) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      have h1 : BitstringEncoding.bitEncode (b :: bs) =
          true :: b :: false :: BitstringEncoding.bitEncode bs := by
        rw [bitEncode_listBool, bitEncode_listBool]; rfl
      rw [h1]
      simp only [BitstringEncoding.delimit, List.cons_append, List.nil_append, List.map_cons,
        List.flatten_cons, ih]

lemma bitEncode_pair_listBool (xs w : List Bool) :
    BitstringEncoding.bitEncode (xs, w) =
      (xs.map fun b : Bool => [true, true, true, b, true, false]).flatten ++
        (false :: BitstringEncoding.bitEncode w) := by
  change BitstringEncoding.delimit (BitstringEncoding.bitEncode xs) ++
      BitstringEncoding.bitEncode w = _
  exact delimit_bitEncode_listBool xs (BitstringEncoding.bitEncode w)

lemma length_bitEncode_listBool (l : List Bool) :
    (BitstringEncoding.bitEncode l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      rw [bitEncode_listBool] at ih ⊢
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega

lemma length_bitEncode_pair_listBool (xs w : List Bool) :
    (BitstringEncoding.bitEncode (xs, w)).length = 6 * xs.length + 1 + 3 * w.length := by
  change (BitstringEncoding.delimit (BitstringEncoding.bitEncode xs) ++
      BitstringEncoding.bitEncode w).length = _
  rw [List.length_append, BitstringEncoding.length_delimit, length_bitEncode_listBool,
    length_bitEncode_listBool]
  omega

/-- Parse `delimit (bitEncode xs)` from `sIn`, pushing `xs.length` `false`s onto `sN`,
leaving `bitEncode w` on `sIn`. -/
def bParseXs : MyBlock :=
  (Block.whilePeek sIn (fun r o => { r with flag := o == some true }) (·.flag)
    (Block.single (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
      (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
        (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
          (.push sN (fun _ => false) .halt))))))))).seq
  (Block.single (.pop sIn (fun r _ => r) .halt))

lemma run_bParseXs (xs rest : List Bool) (r : MyReg) (S : MyStk)
    (hIn : S sIn = BitstringEncoding.delimit (BitstringEncoding.bitEncode xs) ++ rest) :
    BlockRun bParseXs r S { r with flag := false }
      (Function.update (Function.update S sIn rest) sN (List.replicate xs.length false ++ S sN))
      (2 * xs.length + 2) := by
  have hloop : ∀ (ys : List Bool) (r0 : MyReg) (T : MyStk),
      T sIn = (ys.map fun b : Bool => [true, true, true, b, true, false]).flatten ++ (false :: rest) →
      BlockRun
        (Block.whilePeek sIn (fun r o => { r with flag := o == some true }) (·.flag)
          (Block.single (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
            (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
              (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
                (.push sN (fun _ => false) .halt)))))))))
        r0 T { r0 with flag := false }
        (Function.update (Function.update T sIn (false :: rest)) sN
          (List.replicate ys.length false ++ T sN))
        (2 * ys.length + 1) := by
    intro ys
    induction ys with
    | nil =>
        intro r0 T hT
        simp only [List.map_nil, List.flatten_nil, List.nil_append] at hT
        have hupd : Function.update (Function.update T sIn (false :: rest)) sN ([] ++ T sN) = T := by
          funext j
          by_cases h1 : j = sN
          · rw [h1]; simp [Function.update]
          · by_cases h2 : j = sIn
            · rw [h2]; simp [Function.update, hT, (by decide : sIn ≠ sN)]
            · simp [Function.update, h1, h2]
        simp only [List.length_nil, List.replicate_zero]
        rw [hupd]
        simpa [hT] using Block.run_whilePeek_false (k := sIn)
          (setFlag := fun r o => { r with flag := o == some true }) (getFlag := (·.flag))
          (body := Block.single (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
            (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
              (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
                (.push sN (fun _ => false) .halt))))))))
          r0 T (by simp [hT])
    | cons b bs ih =>
        intro r0 T hT
        simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append] at hT
        let rem := (bs.map fun b : Bool => [true, true, true, b, true, false]).flatten ++ (false :: rest)
        let T₁ := Function.update (Function.update T sIn rem) sN (false :: T sN)
        have hbody : BlockRun
            (Block.single (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
              (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
                (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
                  (.push sN (fun _ => false) .halt))))))))
            { r0 with flag := true } T { r0 with flag := true } T₁ 1 := by
          apply Block.run_single
          simp [TM2.stepAux, hT, T₁, rem, Function.update_idem,
            Function.update_of_ne (by decide : sN ≠ sIn)]
        have hT₁In : T₁ sIn = rem := by dsimp only [T₁]; rw [Function.update_of_ne (by decide)]; simp
        have hT₁N : T₁ sN = false :: T sN := by simp [T₁]
        have hrest := ih { r0 with flag := true } T₁ hT₁In
        have hupd : Function.update (Function.update T₁ sIn (false :: rest)) sN
            (List.replicate bs.length false ++ T₁ sN) =
            Function.update (Function.update T sIn (false :: rest)) sN
              (List.replicate (bs.length + 1) false ++ T sN) := by
          funext j
          by_cases h1 : j = sN
          · rw [h1]; simp [hT₁N, List.replicate_succ', List.append_assoc]
          · by_cases h2 : j = sIn
            · rw [h2]; simp [Function.update, (by decide : sIn ≠ sN)]
            · simp [T₁, Function.update, h1, h2]
        rw [hupd] at hrest
        have hstep := Block.run_whilePeek_step (k := sIn)
          (setFlag := fun r o => { r with flag := o == some true }) (getFlag := (·.flag))
          (body := Block.single (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
            (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
              (.pop sIn (fun r _ => r) (.pop sIn (fun r _ => r)
                (.push sN (fun _ => false) .halt))))))))
          (v := r0) (S := T) (by simp [hT]) (by simpa [hT] using hbody) hrest
        exact hstep.mono (by simp; omega)
  rw [delimit_bitEncode_listBool] at hIn
  have h1 := hloop xs r S hIn
  let S₁ := Function.update (Function.update S sIn (false :: rest)) sN
    (List.replicate xs.length false ++ S sN)
  have hpop : BlockRun (Block.single (.pop sIn (fun r _ => r) .halt))
      { r with flag := false } S₁ { r with flag := false }
      (Function.update (Function.update S sIn rest) sN (List.replicate xs.length false ++ S sN)) 1 := by
    apply Block.run_single
    have hS₁In : S₁ sIn = false :: rest := by dsimp only [S₁]; rw [Function.update_of_ne (by decide)]; simp
    have hupd : Function.update S₁ sIn rest =
        Function.update (Function.update S sIn rest) sN (List.replicate xs.length false ++ S sN) := by
      funext j
      by_cases h1 : j = sN
      · rw [h1]; simp [S₁, Function.update, (by decide : sN ≠ sIn)]
      · by_cases h2 : j = sIn
        · rw [h2]; simp [Function.update, (by decide : sIn ≠ sN)]
        · simp [S₁, Function.update, h1, h2]
    simp [TM2.stepAux, hS₁In, hupd]
  exact (h1.seq hpop).mono (by omega)

/-- Parse `bitEncode w` from `sIn` into `sW`, using empty `sT1`. -/
def bParseW : MyBlock :=
  (Block.whilePeek sIn (fun r o => { r with flag := o.isSome }) (·.flag)
    (Block.single (.pop sIn (fun r _ => r)
      (.pop sIn (fun r o => { r with bit1 := o.getD false })
        (.pop sIn (fun r _ => r) (.push sT1 (·.bit1) .halt)))))).seq
  (bRevMove sT1 sW)

lemma run_bParseW (w : List Bool) (r : MyReg) (S : MyStk)
    (hIn : S sIn = BitstringEncoding.bitEncode w) (hT1 : S sT1 = []) (hW : S sW = []) :
    ∃ b1 : Bool,
      BlockRun bParseW r S { r with flag := false, bit1 := b1 }
        (Function.update (Function.update S sIn []) sW w)
        (4 * w.length + 2) := by
  have hloop : ∀ (ws : List Bool) (r0 : MyReg) (T : MyStk),
      T sIn = (ws.map fun b : Bool => [true, b, false]).flatten →
      ∃ b1 : Bool,
        BlockRun
          (Block.whilePeek sIn (fun r o => { r with flag := o.isSome }) (·.flag)
            (Block.single (.pop sIn (fun r _ => r)
              (.pop sIn (fun r o => { r with bit1 := o.getD false })
                (.pop sIn (fun r _ => r) (.push sT1 (·.bit1) .halt))))))
          r0 T { r0 with flag := false, bit1 := b1 }
          (Function.update (Function.update T sIn []) sT1 (ws.reverse ++ T sT1))
          (2 * ws.length + 1) := by
    intro ws
    induction ws with
    | nil =>
        intro r0 T hT
        simp only [List.map_nil, List.flatten_nil] at hT
        refine ⟨r0.bit1, ?_⟩
        have hupd : Function.update (Function.update T sIn []) sT1 ([] ++ T sT1) = T := by
          funext j
          by_cases h1 : j = sT1
          · rw [h1]; simp [Function.update]
          · by_cases h2 : j = sIn
            · rw [h2]; simp [Function.update, hT, (by decide : sIn ≠ sT1)]
            · simp [Function.update, h1, h2]
        rw [List.reverse_nil, hupd]
        simpa [hT] using Block.run_whilePeek_false (k := sIn)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := Block.single (.pop sIn (fun r _ => r)
            (.pop sIn (fun r o => { r with bit1 := o.getD false })
              (.pop sIn (fun r _ => r) (.push sT1 (·.bit1) .halt)))))
          r0 T (by simp [hT])
    | cons b bs ih =>
        intro r0 T hT
        simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append] at hT
        let rem := (bs.map fun b : Bool => [true, b, false]).flatten
        let T₁ := Function.update (Function.update T sIn rem) sT1 (b :: T sT1)
        have hbody : BlockRun
            (Block.single (.pop sIn (fun r _ => r)
              (.pop sIn (fun r o => { r with bit1 := o.getD false })
                (.pop sIn (fun r _ => r) (.push sT1 (·.bit1) .halt)))))
            { r0 with flag := true } T { r0 with flag := true, bit1 := b } T₁ 1 := by
          apply Block.run_single
          simp [TM2.stepAux, hT, T₁, rem, Function.update_idem,
            Function.update_of_ne (by decide : sT1 ≠ sIn)]
        have hT₁In : T₁ sIn = rem := by dsimp only [T₁]; rw [Function.update_of_ne (by decide)]; simp
        have hT₁T1 : T₁ sT1 = b :: T sT1 := by simp [T₁]
        obtain ⟨b1, hrest⟩ := ih { r0 with flag := true, bit1 := b } T₁ hT₁In
        have hupd : Function.update (Function.update T₁ sIn []) sT1 (bs.reverse ++ T₁ sT1) =
            Function.update (Function.update T sIn []) sT1 ((b :: bs).reverse ++ T sT1) := by
          funext j
          by_cases h1 : j = sT1
          · rw [h1]; simp [hT₁T1, List.reverse_cons]
          · by_cases h2 : j = sIn
            · rw [h2]; simp [Function.update, (by decide : sIn ≠ sT1)]
            · simp [T₁, Function.update, h1, h2]
        rw [hupd] at hrest
        have hstep := Block.run_whilePeek_step (k := sIn)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := Block.single (.pop sIn (fun r _ => r)
            (.pop sIn (fun r o => { r with bit1 := o.getD false })
              (.pop sIn (fun r _ => r) (.push sT1 (·.bit1) .halt)))))
          (v := r0) (S := T) (by simp [hT]) (by simpa [hT] using hbody) hrest
        exact ⟨b1, hstep.mono (by simp; omega)⟩
  rw [bitEncode_listBool] at hIn
  obtain ⟨b0, h1⟩ := hloop w r S hIn
  let S₁ := Function.update (Function.update S sIn []) sT1 (w.reverse ++ S sT1)
  obtain ⟨b1, h2⟩ := run_bRevMove (src := sT1) (dst := sW) (by decide)
    { r with flag := false, bit1 := b0 } S₁
  have hS₁T1 : S₁ sT1 = w.reverse := by simp [S₁, hT1]
  have hS₁W : S₁ sW = [] := by
    dsimp only [S₁]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hW
  have hfinal : Function.update (Function.update S₁ sT1 []) sW ((S₁ sT1).reverse ++ S₁ sW) =
      Function.update (Function.update S sIn []) sW w := by
    funext j
    by_cases h1 : j = sW
    · rw [h1]; simp [hS₁T1, hS₁W]
    · by_cases h2 : j = sT1
      · rw [h2]; simp [Function.update, hT1, (by decide : sT1 ≠ sW), (by decide : sT1 ≠ sIn)]
      · by_cases h3 : j = sIn
        · rw [h3]; simp [S₁, Function.update, (by decide : sIn ≠ sW), (by decide : sIn ≠ sT1)]
        · simp [S₁, Function.update, h1, h2, h3]
  rw [hfinal] at h2
  refine ⟨b1, (h1.seq h2).mono ?_⟩
  simp only [hS₁T1, List.length_reverse]
  omega

/-- Encode `S src` into `BitstringEncoding.bitEncode (S src) ++ S dst`, emptying `src` (with empty `tmp`). -/
def bEncodeList (src dst tmp : MyK) : MyBlock :=
  (bRevMove src tmp).seq <|
    Block.whilePeek tmp (fun r o => { r with flag := o.isSome }) (·.flag)
      (Block.single (.pop tmp (fun r o => { r with bit1 := o.getD false })
        (.push dst (fun _ => false) (.push dst (·.bit1) (.push dst (fun _ => true) .halt)))))

lemma run_bEncodeList {src dst tmp : MyK} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (r : MyReg) (S : MyStk) (htmp : S tmp = []) :
    ∃ b1 : Bool,
      BlockRun (bEncodeList src dst tmp) r S { r with flag := false, bit1 := b1 }
        (Function.update (Function.update S src []) dst (BitstringEncoding.bitEncode (S src) ++ S dst))
        (4 * (S src).length + 2) := by
  obtain ⟨b0, h1⟩ := run_bRevMove hst r S
  let S₁ := Function.update (Function.update S src []) tmp ((S src).reverse ++ S tmp)
  have hloop : ∀ (ys : List Bool) (r0 : MyReg) (T : MyStk), T tmp = ys →
      ∃ b1 : Bool,
        BlockRun
          (Block.whilePeek tmp (fun r o => { r with flag := o.isSome }) (·.flag)
            (Block.single (.pop tmp (fun r o => { r with bit1 := o.getD false })
              (.push dst (fun _ => false) (.push dst (·.bit1) (.push dst (fun _ => true) .halt))))))
          r0 T { r0 with flag := false, bit1 := b1 }
          (Function.update (Function.update T tmp []) dst
            (BitstringEncoding.bitEncode ys.reverse ++ T dst))
          (2 * ys.length + 1) := by
    intro ys
    induction ys with
    | nil =>
        intro r0 T hT
        refine ⟨r0.bit1, ?_⟩
        have hupd : Function.update (Function.update T tmp []) dst
            (BitstringEncoding.bitEncode ([] : List Bool).reverse ++ T dst) = T := by
          funext j
          by_cases h1 : j = dst
          · rw [h1]; simp [Function.update, bitEncode_listBool]
          · by_cases h2 : j = tmp
            · rw [h2]; simp [Function.update, hdt.symm, hT]
            · simp [Function.update, h1, h2]
        rw [hupd]
        simpa [hT] using Block.run_whilePeek_false (k := tmp)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := Block.single (.pop tmp (fun r o => { r with bit1 := o.getD false })
            (.push dst (fun _ => false) (.push dst (·.bit1) (.push dst (fun _ => true) .halt)))))
          r0 T (by simp [hT])
    | cons b bs ih =>
        intro r0 T hT
        let T₁ := Function.update (Function.update T tmp bs) dst (true :: b :: false :: T dst)
        have hbody : BlockRun
            (Block.single (.pop tmp (fun r o => { r with bit1 := o.getD false })
              (.push dst (fun _ => false) (.push dst (·.bit1) (.push dst (fun _ => true) .halt)))))
            { r0 with flag := true } T { r0 with flag := true, bit1 := b } T₁ 1 := by
          apply Block.run_single
          simp [TM2.stepAux, hT, T₁, Function.update_of_ne hdt, Function.update_idem]
        have hT₁t : T₁ tmp = bs := by simp [T₁, Function.update_of_ne hdt.symm]
        have hT₁d : T₁ dst = true :: b :: false :: T dst := by simp [T₁]
        obtain ⟨b1, hrest⟩ := ih { r0 with flag := true, bit1 := b } T₁ hT₁t
        have hbe : BitstringEncoding.bitEncode bs.reverse ++ (true :: b :: false :: T dst) =
            BitstringEncoding.bitEncode (b :: bs).reverse ++ T dst := by
          rw [bitEncode_listBool, bitEncode_listBool, List.reverse_cons, List.map_append,
            List.flatten_append]
          simp [List.append_assoc]
        have hupd : Function.update (Function.update T₁ tmp []) dst
            (BitstringEncoding.bitEncode bs.reverse ++ T₁ dst) =
            Function.update (Function.update T tmp []) dst
              (BitstringEncoding.bitEncode (b :: bs).reverse ++ T dst) := by
          funext j
          by_cases h1 : j = dst
          · rw [h1]; simp [hT₁d, hbe]
          · by_cases h2 : j = tmp
            · rw [h2]; simp [Function.update, hdt.symm]
            · simp [T₁, Function.update, h1, h2]
        rw [hupd] at hrest
        have hstep := Block.run_whilePeek_step (k := tmp)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := Block.single (.pop tmp (fun r o => { r with bit1 := o.getD false })
            (.push dst (fun _ => false) (.push dst (·.bit1) (.push dst (fun _ => true) .halt)))))
          (v := r0) (S := T) (by simp [hT]) (by simpa [hT] using hbody) hrest
        exact ⟨b1, hstep.mono (by simp; omega)⟩
  have hS₁t : S₁ tmp = (S src).reverse := by simp [S₁, htmp]
  have hS₁d : S₁ dst = S dst := by simp [S₁, Function.update_of_ne hdt, Function.update_of_ne hsd.symm]
  obtain ⟨b1, h2⟩ := hloop (S src).reverse { r with flag := false, bit1 := b0 } S₁ hS₁t
  have hfinal : Function.update (Function.update S₁ tmp []) dst
      (BitstringEncoding.bitEncode (S src).reverse.reverse ++ S₁ dst) =
      Function.update (Function.update S src []) dst (BitstringEncoding.bitEncode (S src) ++ S dst) := by
    funext j
    by_cases h1 : j = dst
    · rw [h1]; simp [hS₁d]
    · by_cases h2 : j = tmp
      · rw [h2]; simp [Function.update, hdt.symm, hst.symm, htmp]
      · by_cases h3 : j = src
        · rw [h3]; simp [S₁, Function.update, hsd, hst]
        · simp [S₁, Function.update, h1, h2, h3]
  rw [hfinal] at h2
  refine ⟨b1, (h1.seq h2).mono ?_⟩
  simp only [List.length_reverse]
  omega

/-- Encode `S src` into `delimit (bitEncode (S src)) ++ S dst`, emptying `src` (with empty `tmp`). -/
def bEncodeDelimitList (src dst tmp : MyK) : MyBlock :=
  (Block.single (.push dst (fun _ => false) .halt)).seq <|
    (bRevMove src tmp).seq <|
      Block.whilePeek tmp (fun r o => { r with flag := o.isSome }) (·.flag)
        (Block.single (.pop tmp (fun r o => { r with bit1 := o.getD false })
          (.push dst (fun _ => false) (.push dst (fun _ => true)
            (.push dst (·.bit1) (.push dst (fun _ => true)
              (.push dst (fun _ => true) (.push dst (fun _ => true) .halt))))))))

lemma run_bEncodeDelimitList {src dst tmp : MyK} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (r : MyReg) (S : MyStk) (htmp : S tmp = []) :
    ∃ b1 : Bool,
      BlockRun (bEncodeDelimitList src dst tmp) r S { r with flag := false, bit1 := b1 }
        (Function.update (Function.update S src []) dst
          (BitstringEncoding.delimit (BitstringEncoding.bitEncode (S src)) ++ S dst))
        (4 * (S src).length + 3) := by
  let S₀ := Function.update S dst (false :: S dst)
  have h0 : BlockRun (Block.single (.push dst (fun _ => false) .halt)) r S r S₀ 1 :=
    Block.run_single _ r S r S₀ rfl
  obtain ⟨b0, h1⟩ := run_bRevMove hst r S₀
  let S₁ := Function.update (Function.update S₀ src []) tmp ((S₀ src).reverse ++ S₀ tmp)
  have hloop : ∀ (ys : List Bool) (r0 : MyReg) (T : MyStk), T tmp = ys →
      ∃ b1 : Bool,
        BlockRun
          (Block.whilePeek tmp (fun r o => { r with flag := o.isSome }) (·.flag)
            (Block.single (.pop tmp (fun r o => { r with bit1 := o.getD false })
              (.push dst (fun _ => false) (.push dst (fun _ => true)
                (.push dst (·.bit1) (.push dst (fun _ => true)
                  (.push dst (fun _ => true) (.push dst (fun _ => true) .halt)))))))))
          r0 T { r0 with flag := false, bit1 := b1 }
          (Function.update (Function.update T tmp []) dst
            ((ys.reverse.map fun b : Bool => [true, true, true, b, true, false]).flatten ++ T dst))
          (2 * ys.length + 1) := by
    intro ys
    induction ys with
    | nil =>
        intro r0 T hT
        refine ⟨r0.bit1, ?_⟩
        have hupd : Function.update (Function.update T tmp []) dst
            ((([] : List Bool).reverse.map fun b : Bool => [true, true, true, b, true, false]).flatten ++ T dst) = T := by
          funext j
          by_cases h1 : j = dst
          · rw [h1]; simp [Function.update]
          · by_cases h2 : j = tmp
            · rw [h2]; simp [Function.update, hdt.symm, hT]
            · simp [Function.update, h1, h2]
        rw [hupd]
        simpa [hT] using Block.run_whilePeek_false (k := tmp)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := Block.single (.pop tmp (fun r o => { r with bit1 := o.getD false })
            (.push dst (fun _ => false) (.push dst (fun _ => true)
              (.push dst (·.bit1) (.push dst (fun _ => true)
                (.push dst (fun _ => true) (.push dst (fun _ => true) .halt))))))))
          r0 T (by simp [hT])
    | cons b bs ih =>
        intro r0 T hT
        let T₁ := Function.update (Function.update T tmp bs) dst
          (true :: true :: true :: b :: true :: false :: T dst)
        have hbody : BlockRun
            (Block.single (.pop tmp (fun r o => { r with bit1 := o.getD false })
              (.push dst (fun _ => false) (.push dst (fun _ => true)
                (.push dst (·.bit1) (.push dst (fun _ => true)
                  (.push dst (fun _ => true) (.push dst (fun _ => true) .halt))))))))
            { r0 with flag := true } T { r0 with flag := true, bit1 := b } T₁ 1 := by
          apply Block.run_single
          simp [TM2.stepAux, hT, T₁, Function.update_of_ne hdt, Function.update_idem]
        have hT₁t : T₁ tmp = bs := by simp [T₁, Function.update_of_ne hdt.symm]
        have hT₁d : T₁ dst = true :: true :: true :: b :: true :: false :: T dst := by simp [T₁]
        obtain ⟨b1, hrest⟩ := ih { r0 with flag := true, bit1 := b } T₁ hT₁t
        have hbe : (bs.reverse.map fun x : Bool => [true, true, true, x, true, false]).flatten ++
              (true :: true :: true :: b :: true :: false :: T dst) =
            ((b :: bs).reverse.map fun x : Bool => [true, true, true, x, true, false]).flatten ++ T dst := by
          rw [List.reverse_cons, List.map_append, List.flatten_append]
          simp [List.append_assoc]
        have hupd : Function.update (Function.update T₁ tmp []) dst
            ((bs.reverse.map fun x : Bool => [true, true, true, x, true, false]).flatten ++ T₁ dst) =
            Function.update (Function.update T tmp []) dst
              (((b :: bs).reverse.map fun x : Bool => [true, true, true, x, true, false]).flatten ++ T dst) := by
          funext j
          by_cases h1 : j = dst
          · rw [h1]; simp [hT₁d, hbe]
          · by_cases h2 : j = tmp
            · rw [h2]; simp [Function.update, hdt.symm]
            · simp [T₁, Function.update, h1, h2]
        rw [hupd] at hrest
        have hstep := Block.run_whilePeek_step (k := tmp)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := Block.single (.pop tmp (fun r o => { r with bit1 := o.getD false })
            (.push dst (fun _ => false) (.push dst (fun _ => true)
              (.push dst (·.bit1) (.push dst (fun _ => true)
                (.push dst (fun _ => true) (.push dst (fun _ => true) .halt))))))))
          (v := r0) (S := T) (by simp [hT]) (by simpa [hT] using hbody) hrest
        exact ⟨b1, hstep.mono (by simp; omega)⟩
  have hS₀src : S₀ src = S src := by simp [S₀, Function.update_of_ne hsd]
  have hS₀tmp : S₀ tmp = [] := by simp [S₀, Function.update_of_ne hdt.symm, htmp]
  have hS₁t : S₁ tmp = (S src).reverse := by simp [S₁, hS₀src, hS₀tmp]
  have hS₁d : S₁ dst = false :: S dst := by
    simp [S₁, S₀, Function.update_of_ne hdt, Function.update_of_ne hsd.symm]
  obtain ⟨b1, h2⟩ := hloop (S src).reverse { r with flag := false, bit1 := b0 } S₁ hS₁t
  have hfinal : Function.update (Function.update S₁ tmp []) dst
      (((S src).reverse.reverse.map fun x : Bool => [true, true, true, x, true, false]).flatten ++ S₁ dst) =
      Function.update (Function.update S src []) dst
        (BitstringEncoding.delimit (BitstringEncoding.bitEncode (S src)) ++ S dst) := by
    funext j
    by_cases h1 : j = dst
    · rw [h1]; simp [hS₁d, delimit_bitEncode_listBool]
    · by_cases h2 : j = tmp
      · rw [h2]; simp [Function.update, hdt.symm, hst.symm, htmp]
      · by_cases h3 : j = src
        · rw [h3]; simp [S₁, Function.update, hsd, hst]
        · simp [S₁, S₀, Function.update, h1, h2, h3]
  rw [hfinal] at h2
  refine ⟨b1, (h0.seq (h1.seq h2)).mono ?_⟩
  simp only [hS₀src, List.length_reverse]
  omega

/-- Helper to update carry safely within `Fin 16`. -/
def mulCarryStep (C : ℕ) (b : Bool) (c : Fin 16) : Fin 16 :=
  ⟨((C * (if b then 1 else 0) + c.val) / 2) % 16, Nat.mod_lt _ (by decide)⟩

def mulBitOut (C : ℕ) (b : Bool) (c : Fin 16) : Bool :=
  decide ((C * (if b then 1 else 0) + c.val) % 2 = 1)

/-- Multiply LSB-first binary integer on `src` by constant `C ≤ 12`, putting result on `dst`
(emptying `src`, using empty `tmp`, assuming `dst = []`). -/
def bMulConst (C : ℕ) (src dst tmp : MyK) : MyBlock :=
  (Block.single (.load (fun r => { r with carry := 0 }) .halt)).seq <|
    (Block.whilePeek src (fun r o => { r with flag := o.isSome }) (·.flag)
      (Block.single (.pop src (fun r o => { r with bit1 := o.getD false })
        (.load (fun r => { r with
          bit2 := mulBitOut C r.bit1 r.carry,
          carry := mulCarryStep C r.bit1 r.carry })
          (.push tmp (·.bit2) .halt))))).seq <|
    (Block.while (fun r => decide (r.carry.val ≠ 0))
      (Block.single (.load (fun r => { r with
        bit2 := decide (r.carry.val % 2 = 1),
        carry := ⟨r.carry.val / 2, by omega⟩ })
        (.push tmp (·.bit2) .halt)))).seq <|
    (bRevMove tmp dst)

lemma run_bMulConst (C : ℕ) (hC : C ≤ 12) {src dst tmp : MyK}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (r : MyReg) (S : MyStk) (hdst : S dst = []) (htmp : S tmp = []) :
    ∃ b1 b2 : Bool,
      BlockRun (bMulConst C src dst tmp) r S
        { r with flag := false, bit1 := b1, bit2 := b2, carry := 0 }
        (Function.update (Function.update S src []) dst (mulConstBits C 0 (S src)))
        (4 * (S src).length + 20) := by
  have h0 : BlockRun (Block.single (.load (fun r => { r with carry := 0 }) .halt))
      r S { r with carry := 0 } S 1 := Block.run_single _ r S _ S rfl
  -- Loop 1: consume src into tmp (reversed) with carry < 12
  have hflush : ∀ (c : Fin 16) (r0 : MyReg) (T : MyStk), r0.carry = c →
      ∃ b2 : Bool,
        BlockRun
          (Block.while (fun r => decide (r.carry.val ≠ 0))
            (Block.single (.load (fun r => { r with
              bit2 := decide (r.carry.val % 2 = 1),
              carry := ⟨r.carry.val / 2, by omega⟩ })
              (.push tmp (·.bit2) .halt))))
          r0 T { r0 with bit2 := b2, carry := 0 }
          (Function.update T tmp ((flushCarry c.val).reverse ++ T tmp))
          (2 * (flushCarry c.val).length + 1) := by
    intro c
    rcases c with ⟨cv, hcv⟩
    induction cv using Nat.strongRecOn with
    | ind cv ih =>
        intro r0 T hrc
        cases cv with
        | zero =>
            refine ⟨r0.bit2, ?_⟩
            have hupd : Function.update T tmp ((flushCarry 0).reverse ++ T tmp) = T := by
              funext j; by_cases h : j = tmp
              · rw [h]; simp [Function.update, flushCarry]
              · simp [Function.update, h]
            have hreq : { r0 with bit2 := r0.bit2, carry := 0 } = r0 := by
              cases r0; simp at hrc; subst hrc; rfl
            rw [hupd, hreq]
            simp only [flushCarry, List.length_nil, mul_zero, zero_add]
            apply Block.run_while_false
            simp [hrc]
        | succ m =>
            let cnext : Fin 16 := ⟨(m + 1) / 2, by omega⟩
            let bout := decide ((m + 1) % 2 = 1)
            let r1 := { r0 with bit2 := bout, carry := cnext }
            let T₁ := Function.update T tmp (bout :: T tmp)
            have hbody : BlockRun
                (Block.single (.load (fun r => { r with
                  bit2 := decide (r.carry.val % 2 = 1),
                  carry := ⟨r.carry.val / 2, by omega⟩ })
                  (.push tmp (·.bit2) .halt)))
                r0 T r1 T₁ 1 := by
              apply Block.run_single
              simp [TM2.stepAux, hrc, r1, T₁, bout, cnext]
            obtain ⟨b2, hrest⟩ := ih ((m + 1) / 2) (by omega) (by omega) r1 T₁ rfl
            have hupd : Function.update T₁ tmp ((flushCarry ((m + 1) / 2)).reverse ++ T₁ tmp) =
                Function.update T tmp ((flushCarry (m + 1)).reverse ++ T tmp) := by
              funext j; by_cases h : j = tmp
              · rw [h]; simp [T₁, flushCarry, bout, List.reverse_cons]
              · simp [T₁, Function.update, h]
            rw [hupd] at hrest
            have hstep := Block.run_while_step (v := r0) (S := T) (by simp [hrc]) hbody hrest
            have hreq : { r1 with bit2 := b2, carry := 0 } = { r0 with bit2 := b2, carry := 0 } := by
              cases r0; rfl
            rw [hreq] at hstep
            refine ⟨b2, hstep.mono ?_⟩
            simp only [flushCarry, List.length_cons]
            omega
  have hloop : ∀ (xs : List Bool) (c : Fin 16) (hc : c.val < 12) (r0 : MyReg) (T : MyStk),
      T src = xs → r0.carry = c →
      ∃ (b1 b2 : Bool) (cf : Fin 16), cf.val < 12 ∧
        BlockRun
          (Block.whilePeek src (fun r o => { r with flag := o.isSome }) (·.flag)
            (Block.single (.pop src (fun r o => { r with bit1 := o.getD false })
              (.load (fun r => { r with
                bit2 := mulBitOut C r.bit1 r.carry,
                carry := mulCarryStep C r.bit1 r.carry })
                (.push tmp (·.bit2) .halt)))))
          r0 T { r0 with flag := false, bit1 := b1, bit2 := b2, carry := cf }
          (Function.update (Function.update T src []) tmp
            (((mulConstBits C c.val xs).take xs.length).reverse ++ T tmp))
          (2 * xs.length + 1) ∧
        (mulConstBits C c.val xs).drop xs.length = flushCarry cf.val := by
    intro xs
    induction xs with
    | nil =>
        intro c hc r0 T hT hrc
        refine ⟨r0.bit1, r0.bit2, c, hc, ?_, by simp [mulConstBits]⟩
        have hupd : Function.update (Function.update T src []) tmp ([] ++ T tmp) = T := by
          funext j
          by_cases h1 : j = tmp
          · rw [h1]; simp [Function.update]
          · by_cases h2 : j = src
            · rw [h2]; simp [Function.update, hst, hT]
            · simp [Function.update, h1, h2]
        have hreq : { r0 with flag := false, bit1 := r0.bit1, bit2 := r0.bit2, carry := c } =
            { r0 with flag := false } := by
          cases r0; simp at hrc ⊢; exact hrc.symm
        simp only [List.length_nil, List.take_zero, List.reverse_nil, hupd, hreq]
        simpa [hT] using Block.run_whilePeek_false (k := src)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := Block.single (.pop src (fun r o => { r with bit1 := o.getD false })
            (.load (fun r => { r with
              bit2 := mulBitOut C r.bit1 r.carry,
              carry := mulCarryStep C r.bit1 r.carry })
              (.push tmp (·.bit2) .halt))))
          r0 T (by simp [hT])
    | cons b bs ih =>
        intro c hc r0 T hT hrc
        let v := C * (if b then 1 else 0) + c.val
        have hv12 : v / 2 < 12 := by cases b <;> simp [v] <;> omega
        let c' : Fin 16 := ⟨v / 2, by omega⟩
        have hcstep : mulCarryStep C b c = c' := by
          apply Fin.ext
          change ((C * (if b then 1 else 0) + c.val) / 2) % 16 = v / 2
          exact Nat.mod_eq_of_lt (by omega)
        let bout := mulBitOut C b c
        let r1 := { r0 with flag := true, bit1 := b, bit2 := bout, carry := c' }
        let T₁ := Function.update (Function.update T src bs) tmp (bout :: T tmp)
        have hbody : BlockRun
            (Block.single (.pop src (fun r o => { r with bit1 := o.getD false })
              (.load (fun r => { r with
                bit2 := mulBitOut C r.bit1 r.carry,
                carry := mulCarryStep C r.bit1 r.carry })
                (.push tmp (·.bit2) .halt))))
            { r0 with flag := true } T r1 T₁ 1 := by
          apply Block.run_single
          dsimp only [TM2.stepAux]
          rw [hT, List.head?_cons, Option.getD_some, List.tail_cons, hrc, hcstep]
          have htmp_upd : Function.update T src bs tmp = T tmp := Function.update_of_ne hst.symm _ _
          rw [htmp_upd]
        have hT₁s : T₁ src = bs := by simp [T₁, Function.update_of_ne hst]
        have hT₁t : T₁ tmp = bout :: T tmp := by simp [T₁]
        obtain ⟨b1, b2, cf, hcf, hrest, hdrop⟩ := ih c' hv12 r1 T₁ hT₁s rfl
        have htake : (mulConstBits C c.val (b :: bs)).take (b :: bs).length =
            bout :: (mulConstBits C c'.val bs).take bs.length := by
          simp [mulConstBits, bout, mulBitOut, c', v]
        have hupd : Function.update (Function.update T₁ src []) tmp
            (((mulConstBits C c'.val bs).take bs.length).reverse ++ T₁ tmp) =
            Function.update (Function.update T src []) tmp
              (((mulConstBits C c.val (b :: bs)).take (b :: bs).length).reverse ++ T tmp) := by
          funext j
          by_cases h1 : j = tmp
          · rw [h1]; simp only [Function.update_self, hT₁t, htake, List.reverse_cons,
              List.append_assoc, List.singleton_append]
          · by_cases h2 : j = src
            · rw [h2]; simp [Function.update_of_ne hst, Function.update_self]
            · simp [T₁, Function.update, h1, h2]
        rw [hupd] at hrest
        have hstep := Block.run_whilePeek_step (k := src)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := Block.single (.pop src (fun r o => { r with bit1 := o.getD false })
            (.load (fun r => { r with
              bit2 := mulBitOut C r.bit1 r.carry,
              carry := mulCarryStep C r.bit1 r.carry })
              (.push tmp (·.bit2) .halt))))
          (v := r0) (S := T) (by simp [hT]) (by simpa [hT] using hbody) hrest
        have hreq : { r1 with flag := false, bit1 := b1, bit2 := b2, carry := cf } =
            { r0 with flag := false, bit1 := b1, bit2 := b2, carry := cf } := by
          cases r0; rfl
        rw [hreq] at hstep
        refine ⟨b1, b2, cf, hcf, hstep.mono (by simp; omega), ?_⟩
        simpa [mulConstBits, c', v] using hdrop
  obtain ⟨b1, b2a, cf, hcf, h1, hdrop⟩ := hloop (S src) 0 (by decide) { r with carry := 0 } S rfl rfl
  let S₁ := Function.update (Function.update S src []) tmp
    (((mulConstBits C 0 (S src)).take (S src).length).reverse ++ S tmp)
  obtain ⟨b2, h2⟩ := hflush cf { r with flag := false, bit1 := b1, bit2 := b2a, carry := cf } S₁ rfl
  let S₂ := Function.update S₁ tmp ((flushCarry cf.val).reverse ++ S₁ tmp)
  have hS₂t : S₂ tmp = (mulConstBits C 0 (S src)).reverse := by
    simp only [S₂, S₁, Function.update_self, htmp, List.append_nil]
    rw [← hdrop, ← List.reverse_append, Fin.val_zero, List.take_append_drop]
  obtain ⟨b1f, h3⟩ := run_bRevMove hdt.symm
    { r with flag := false, bit1 := b1, bit2 := b2, carry := 0 } S₂
  have hfinal : Function.update (Function.update S₂ tmp []) dst ((S₂ tmp).reverse ++ S₂ dst) =
      Function.update (Function.update S src []) dst (mulConstBits C 0 (S src)) := by
    funext j
    by_cases h1 : j = dst
    · rw [h1]
      have hS₂d : S₂ dst = [] := by
        simp [S₂, S₁, Function.update_of_ne hdt, Function.update_of_ne hsd.symm, hdst]
      simp [hS₂t, hS₂d]
    · by_cases h2 : j = tmp
      · rw [h2]; simp [Function.update, hdt.symm, hst.symm, htmp]
      · by_cases h3 : j = src
        · rw [h3]; simp [S₂, S₁, Function.update, hsd, hst]
        · simp [S₂, S₁, Function.update, h1, h2, h3]
  rw [hfinal] at h3
  have htot := h0.seq (h1.seq (h2.seq h3))
  have hflen := length_flushCarry_le_four cf.val (by omega)
  have hmlen := length_mulConstBits_le C hC (S src) 0 (by decide)
  refine ⟨b1f, b2, htot.mono ?_⟩
  simp only [hS₂t, List.length_reverse]
  omega

/-- Set `flag := (S a).isSome || (S b).isSome` using `bit1` as scratch. -/
def bSetOrFlag (a b : MyK) : MyBlock :=
  Block.single (.peek a (fun r o => { r with bit1 := o.isSome })
    (.peek b (fun r o => { r with flag := r.bit1 || o.isSome }) .halt))

lemma run_bSetOrFlag (a b : MyK) (r : MyReg) (S : MyStk) :
    BlockRun (bSetOrFlag a b) r S
      { r with bit1 := (S a).head?.isSome, flag := (S a).head?.isSome || (S b).head?.isSome } S 1 := by
  apply Block.run_single
  simp [TM2.stepAux]

/-- Compare `natOfBits (S a) < natOfBits (S b)`, consuming `a` and `b`, storing result in `r.bit3`. -/
def bCmp (a b : MyK) : MyBlock :=
  (Block.single (.load (fun r => { r with bit3 := false }) .halt)).seq <|
    (bSetOrFlag a b).seq <|
      Block.while (·.flag)
        ((Block.single (.pop a (fun r o => { r with bit1 := o.getD false })
          (.pop b (fun r o => { r with bit2 := o.getD false })
            (.load (fun r => { r with bit3 := if r.bit1 = r.bit2 then r.bit3 else r.bit2 }) .halt)))).seq
          (bSetOrFlag a b))

lemma run_bCmp {a b : MyK} (hab : a ≠ b) (r : MyReg) (S : MyStk) :
    ∃ b1 b2 : Bool,
      BlockRun (bCmp a b) r S
        { r with flag := false, bit1 := b1, bit2 := b2, bit3 := cmpBitsAux false (S a) (S b) }
        (Function.update (Function.update S a []) b [])
        (3 * max (S a).length (S b).length + 3) := by
  have hloop : ∀ (N : ℕ) (r0 : MyReg) (T : MyStk),
      max (T a).length (T b).length ≤ N →
      r0.flag = ((T a).head?.isSome || (T b).head?.isSome) →
      ∃ b1 b2 : Bool,
        BlockRun
          (Block.while (·.flag)
            ((Block.single (.pop a (fun r o => { r with bit1 := o.getD false })
              (.pop b (fun r o => { r with bit2 := o.getD false })
                (.load (fun r => { r with bit3 := if r.bit1 = r.bit2 then r.bit3 else r.bit2 }) .halt)))).seq
              (bSetOrFlag a b)))
          r0 T
          { r0 with flag := false, bit1 := b1, bit2 := b2, bit3 := cmpBitsAux r0.bit3 (T a) (T b) }
          (Function.update (Function.update T a []) b [])
          (3 * N + 1) := by
    intro N
    induction N with
    | zero =>
        intro r0 T hN hfl
        have ha0 : T a = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hb0 : T b = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hfl0 : r0.flag = false := by simp [hfl, ha0, hb0]
        refine ⟨r0.bit1, r0.bit2, ?_⟩
        have hupd : Function.update (Function.update T a []) b [] = T := by
          funext j; by_cases h1 : j = b
          · rw [h1]; simp [Function.update, hb0]
          · by_cases h2 : j = a
            · rw [h2]; simp [Function.update, hab, ha0]
            · simp [Function.update, h1, h2]
        have hreq :
            { r0 with flag := false, bit1 := r0.bit1, bit2 := r0.bit2, bit3 := cmpBitsAux r0.bit3 (T a) (T b) } = r0 := by
          cases r0; simp [ha0, hb0, cmpBitsAux] at hfl0 ⊢; exact hfl0
        rw [hupd, hreq]
        exact Block.run_while_false r0 T hfl0
    | succ N ih =>
        intro r0 T hN hfl
        by_cases hemp : T a = [] ∧ T b = []
        · rcases hemp with ⟨ha0, hb0⟩
          have hfl0 : r0.flag = false := by simp [hfl, ha0, hb0]
          refine ⟨r0.bit1, r0.bit2, ?_⟩
          have hupd : Function.update (Function.update T a []) b [] = T := by
            funext j; by_cases h1 : j = b
            · rw [h1]; simp [Function.update, hb0]
            · by_cases h2 : j = a
              · rw [h2]; simp [Function.update, hab, ha0]
              · simp [Function.update, h1, h2]
          have hreq :
              { r0 with flag := false, bit1 := r0.bit1, bit2 := r0.bit2, bit3 := cmpBitsAux r0.bit3 (T a) (T b) } = r0 := by
            cases r0; simp [ha0, hb0, cmpBitsAux] at hfl0 ⊢; exact hfl0
          rw [hupd, hreq]
          exact (Block.run_while_false r0 T hfl0).mono (by omega)
        · have hfl1 : r0.flag = true := by
            rw [hfl]
            cases ha : T a <;> cases hb : T b <;> simp_all
          let ba := (T a).headD false
          let bb := (T b).headD false
          let b3' := if ba = bb then r0.bit3 else bb
          let r1 := { r0 with bit1 := ba, bit2 := bb, bit3 := b3' }
          let T₁ := Function.update (Function.update T a (T a).tail) b (T b).tail
          have hbody1 : BlockRun
              (Block.single (.pop a (fun r o => { r with bit1 := o.getD false })
                (.pop b (fun r o => { r with bit2 := o.getD false })
                  (.load (fun r => { r with bit3 := if r.bit1 = r.bit2 then r.bit3 else r.bit2 }) .halt))))
              r0 T r1 T₁ 1 := by
            apply Block.run_single
            have hha : (T a).head?.getD false = ba := by cases h : T a <;> simp [ba, h]
            have hhb : (T b).head?.getD false = bb := by cases h : T b <;> simp [bb, h]
            simp [TM2.stepAux, Function.update_of_ne hab.symm, hha, hhb, r1, T₁, b3']
          have hbody2 := run_bSetOrFlag a b r1 T₁
          have hT₁a : T₁ a = (T a).tail := by simp [T₁, Function.update_of_ne hab]
          have hT₁b : T₁ b = (T b).tail := by simp [T₁]
          have hmax : max (T₁ a).length (T₁ b).length ≤ N := by
            rw [hT₁a, hT₁b]
            cases ha : T a <;> cases hb : T b <;> simp_all <;> omega
          let r2 := { r1 with bit1 := (T₁ a).head?.isSome, flag := (T₁ a).head?.isSome || (T₁ b).head?.isSome }
          obtain ⟨b1, b2, hrest⟩ := ih r2 T₁ hmax rfl
          have hcmp : cmpBitsAux b3' (T₁ a) (T₁ b) = cmpBitsAux r0.bit3 (T a) (T b) := by
            rw [hT₁a, hT₁b]
            cases ha : T a with
            | nil =>
                cases hb : T b with
                | nil => exact False.elim (hemp ⟨ha, hb⟩)
                | cons y ys => cases y <;> simp [ba, bb, b3', ha, hb, cmpBitsAux]
            | cons x xs =>
                cases hb : T b with
                | nil => cases x <;> simp [ba, bb, b3', ha, hb, cmpBitsAux]
                | cons y ys => simp [ba, bb, b3', ha, hb, cmpBitsAux]
          have hupd : Function.update (Function.update T₁ a []) b [] =
              Function.update (Function.update T a []) b [] := by
            funext j; by_cases h1 : j = b
            · rw [h1]; simp [Function.update]
            · by_cases h2 : j = a
              · rw [h2]; simp [Function.update, hab]
              · simp [T₁, Function.update, h1, h2]
          rw [hupd] at hrest
          have hstep := Block.run_while_step hfl1 (hbody1.seq hbody2) hrest
          refine ⟨b1, b2, ?_⟩
          have hreq : { r2 with flag := false, bit1 := b1, bit2 := b2, bit3 := cmpBitsAux r2.bit3 (T₁ a) (T₁ b) } =
              { r0 with flag := false, bit1 := b1, bit2 := b2, bit3 := cmpBitsAux r0.bit3 (T a) (T b) } := by
            cases r0; simp [r2, r1, hcmp]
          rw [hreq] at hstep
          exact hstep.mono (by omega)
  have h0 : BlockRun (Block.single (.load (fun r => { r with bit3 := false }) .halt))
      r S { r with bit3 := false } S 1 := Block.run_single _ r S _ S rfl
  have h1 := run_bSetOrFlag a b { r with bit3 := false } S
  let rInit := { r with bit3 := false, bit1 := (S a).head?.isSome, flag := (S a).head?.isSome || (S b).head?.isSome }
  obtain ⟨b1, b2, h2⟩ := hloop (max (S a).length (S b).length) rInit S le_rfl rfl
  exact ⟨b1, b2, (h0.seq (h1.seq h2)).mono (by omega)⟩

/-- Subtract `S a - S b` (LSB-first), consuming `a` and `b`, putting result on `dst`
(assuming `dst = [], tmp = []`). -/
def bSub (a b dst tmp : MyK) : MyBlock :=
  (Block.single (.load (fun r => { r with bit3 := false }) .halt)).seq <|
    (bSetOrFlag a b).seq <|
      (Block.while (·.flag)
        ((Block.single (.pop a (fun r o => { r with bit1 := o.getD false })
          (.pop b (fun r o => { r with bit2 := o.getD false })
            (.push tmp (fun r => xor r.bit1 (xor r.bit2 r.bit3))
              (.load (fun r => { r with bit3 := ((!r.bit1) && (r.bit2 || r.bit3)) || (r.bit2 && r.bit3) })
                .halt))))).seq
          (bSetOrFlag a b))).seq <|
      (bRevMove tmp dst)

lemma run_bSub {a b dst tmp : MyK}
    (hab : a ≠ b) (had : a ≠ dst) (hat : a ≠ tmp)
    (hbd : b ≠ dst) (hbt : b ≠ tmp) (hdt : dst ≠ tmp)
    (r : MyReg) (S : MyStk) (hdst : S dst = []) (htmp : S tmp = []) :
    ∃ b1 b2 b3 : Bool,
      BlockRun (bSub a b dst tmp) r S
        { r with flag := false, bit1 := b1, bit2 := b2, bit3 := b3 }
        (Function.update (Function.update (Function.update S a []) b []) dst
          (subBitsAux false (S a) (S b)))
        (5 * max (S a).length (S b).length + 4) := by
  have hloop : ∀ (N : ℕ) (r0 : MyReg) (T : MyStk),
      max (T a).length (T b).length ≤ N →
      r0.flag = ((T a).head?.isSome || (T b).head?.isSome) →
      ∃ b1 b2 b3 : Bool,
        BlockRun
          (Block.while (·.flag)
            ((Block.single (.pop a (fun r o => { r with bit1 := o.getD false })
              (.pop b (fun r o => { r with bit2 := o.getD false })
                (.push tmp (fun r => xor r.bit1 (xor r.bit2 r.bit3))
                  (.load (fun r => { r with bit3 := ((!r.bit1) && (r.bit2 || r.bit3)) || (r.bit2 && r.bit3) })
                    .halt))))).seq
              (bSetOrFlag a b)))
          r0 T
          { r0 with flag := false, bit1 := b1, bit2 := b2, bit3 := b3 }
          (Function.update (Function.update (Function.update T a []) b []) tmp
            ((subBitsAux r0.bit3 (T a) (T b)).reverse ++ T tmp))
          (3 * N + 1) := by
    intro N
    induction N with
    | zero =>
        intro r0 T hN hfl
        have ha0 : T a = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hb0 : T b = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hfl0 : r0.flag = false := by simp [hfl, ha0, hb0]
        refine ⟨r0.bit1, r0.bit2, r0.bit3, ?_⟩
        have hupd : Function.update (Function.update (Function.update T a []) b []) tmp
            ((subBitsAux r0.bit3 (T a) (T b)).reverse ++ T tmp) = T := by
          funext j
          by_cases h1 : j = tmp
          · rw [h1]; simp [Function.update, ha0, hb0, subBitsAux]
          · by_cases h2 : j = b
            · rw [h2]; simp [Function.update, hbt, hb0]
            · by_cases h3 : j = a
              · rw [h3]; simp [Function.update, hat, hab, ha0]
              · simp [Function.update, h1, h2, h3]
        have hreq : { r0 with flag := false, bit1 := r0.bit1, bit2 := r0.bit2, bit3 := r0.bit3 } = r0 := by
          cases r0; simp at hfl0 ⊢; exact hfl0
        rw [hupd, hreq]
        exact Block.run_while_false r0 T hfl0
    | succ N ih =>
        intro r0 T hN hfl
        by_cases hemp : T a = [] ∧ T b = []
        · rcases hemp with ⟨ha0, hb0⟩
          have hfl0 : r0.flag = false := by simp [hfl, ha0, hb0]
          refine ⟨r0.bit1, r0.bit2, r0.bit3, ?_⟩
          have hupd : Function.update (Function.update (Function.update T a []) b []) tmp
              ((subBitsAux r0.bit3 (T a) (T b)).reverse ++ T tmp) = T := by
            funext j
            by_cases h1 : j = tmp
            · rw [h1]; simp [Function.update, ha0, hb0, subBitsAux]
            · by_cases h2 : j = b
              · rw [h2]; simp [Function.update, hbt, hb0]
              · by_cases h3 : j = a
                · rw [h3]; simp [Function.update, hat, hab, ha0]
                · simp [Function.update, h1, h2, h3]
          have hreq : { r0 with flag := false, bit1 := r0.bit1, bit2 := r0.bit2, bit3 := r0.bit3 } = r0 := by
            cases r0; simp at hfl0 ⊢; exact hfl0
          rw [hupd, hreq]
          exact (Block.run_while_false r0 T hfl0).mono (by omega)
        · have hfl1 : r0.flag = true := by
            rw [hfl]
            cases ha : T a <;> cases hb : T b <;> simp_all
          let ba := (T a).headD false
          let bb := (T b).headD false
          let dbit := xor ba (xor bb r0.bit3)
          let b3' := ((!ba) && (bb || r0.bit3)) || (bb && r0.bit3)
          let r1 := { r0 with bit1 := ba, bit2 := bb, bit3 := b3' }
          let T₁ := Function.update (Function.update (Function.update T a (T a).tail) b (T b).tail)
            tmp (dbit :: T tmp)
          have hbody1 : BlockRun
              (Block.single (.pop a (fun r o => { r with bit1 := o.getD false })
                (.pop b (fun r o => { r with bit2 := o.getD false })
                  (.push tmp (fun r => xor r.bit1 (xor r.bit2 r.bit3))
                    (.load (fun r => { r with bit3 := ((!r.bit1) && (r.bit2 || r.bit3)) || (r.bit2 && r.bit3) })
                      .halt)))))
              r0 T r1 T₁ 1 := by
            apply Block.run_single
            have hha : (T a).head?.getD false = ba := by cases h : T a <;> simp [ba, h]
            have hhb : (T b).head?.getD false = bb := by cases h : T b <;> simp [bb, h]
            simp [TM2.stepAux, Function.update_of_ne hab.symm, Function.update_of_ne hat.symm,
              Function.update_of_ne hbt.symm, hha, hhb, r1, T₁, dbit, b3']
          have hbody2 := run_bSetOrFlag a b r1 T₁
          have hT₁a : T₁ a = (T a).tail := by simp [T₁, Function.update_of_ne hat, Function.update_of_ne hab]
          have hT₁b : T₁ b = (T b).tail := by simp [T₁, Function.update_of_ne hbt]
          have hT₁t : T₁ tmp = dbit :: T tmp := by simp [T₁]
          have hmax : max (T₁ a).length (T₁ b).length ≤ N := by
            rw [hT₁a, hT₁b]
            cases ha : T a <;> cases hb : T b <;> simp_all <;> omega
          let r2 := { r1 with bit1 := (T₁ a).head?.isSome, flag := (T₁ a).head?.isSome || (T₁ b).head?.isSome }
          obtain ⟨b1, b2, b3, hrest⟩ := ih r2 T₁ hmax rfl
          have hsub_step : subBitsAux r0.bit3 (T a) (T b) = dbit :: subBitsAux b3' (T₁ a) (T₁ b) := by
            rw [hT₁a, hT₁b]
            cases ha : T a with
            | nil =>
                cases hb : T b with
                | nil => exact False.elim (hemp ⟨ha, hb⟩)
                | cons y ys =>
                    cases y <;> cases hbr : r0.bit3 <;> simp [ba, bb, dbit, b3', ha, hb, hbr, subBitsAux]
            | cons x xs =>
                cases hb : T b with
                | nil =>
                    cases x <;> cases hbr : r0.bit3 <;> simp [ba, bb, dbit, b3', ha, hb, hbr, subBitsAux]
                | cons y ys => simp [ba, bb, dbit, b3', ha, hb, subBitsAux]
          have hupd : Function.update (Function.update (Function.update T₁ a []) b []) tmp
              ((subBitsAux b3' (T₁ a) (T₁ b)).reverse ++ T₁ tmp) =
              Function.update (Function.update (Function.update T a []) b []) tmp
                ((subBitsAux r0.bit3 (T a) (T b)).reverse ++ T tmp) := by
            funext j
            by_cases h1 : j = tmp
            · rw [h1]; simp [hT₁t, hsub_step, List.reverse_cons]
            · by_cases h2 : j = b
              · rw [h2]; simp [Function.update, hbt]
              · by_cases h3 : j = a
                · rw [h3]; simp [Function.update, hat, hab]
                · simp [T₁, Function.update, h1, h2, h3]
          rw [hupd] at hrest
          have hstep := Block.run_while_step hfl1 (hbody1.seq hbody2) hrest
          exact ⟨b1, b2, b3, hstep.mono (by omega)⟩
  have h0 : BlockRun (Block.single (.load (fun r => { r with bit3 := false }) .halt))
      r S { r with bit3 := false } S 1 := Block.run_single _ r S _ S rfl
  have h1 := run_bSetOrFlag a b { r with bit3 := false } S
  let rInit := { r with bit3 := false, bit1 := (S a).head?.isSome, flag := (S a).head?.isSome || (S b).head?.isSome }
  obtain ⟨b1a, b2, b3, h2⟩ := hloop (max (S a).length (S b).length) rInit S le_rfl rfl
  let S₁ := Function.update (Function.update (Function.update S a []) b []) tmp
    ((subBitsAux false (S a) (S b)).reverse ++ S tmp)
  have hS₁t : S₁ tmp = (subBitsAux false (S a) (S b)).reverse := by simp [S₁, htmp]
  obtain ⟨b1, h3⟩ := run_bRevMove hdt.symm
    { r with flag := false, bit1 := b1a, bit2 := b2, bit3 := b3 } S₁
  have hfinal : Function.update (Function.update S₁ tmp []) dst ((S₁ tmp).reverse ++ S₁ dst) =
      Function.update (Function.update (Function.update S a []) b []) dst
        (subBitsAux false (S a) (S b)) := by
    funext j
    by_cases h1 : j = dst
    · rw [h1]
      have hS₁d : S₁ dst = [] := by
        simp [S₁, Function.update_of_ne hdt, Function.update_of_ne hbd.symm,
          Function.update_of_ne had.symm, hdst]
      simp [hS₁t, hS₁d]
    · by_cases h2 : j = tmp
      · rw [h2]; simp [Function.update, hdt.symm, hbt.symm, hat.symm, htmp]
      · by_cases h3 : j = b
        · rw [h3]; simp [S₁, Function.update, hbd, hbt]
        · by_cases h4 : j = a
          · rw [h4]; simp [S₁, Function.update, had, hat, hab]
          · simp [S₁, Function.update, h1, h2, h3, h4]
  rw [hfinal] at h3
  refine ⟨b1, b2, b3, (h0.seq (h1.seq (h2.seq h3))).mono ?_⟩
  simp only [hS₁t, List.length_reverse, length_subBitsAux]
  omega

end ConcreteBlocks

/-! ## Section 3c: Arithmetic Decoder Loop and Row-XOR Blocks -/

section ArithAndXorBlocks

def bArithDecPre : MyBlock :=
  (bMulConst 12 sNum sA sT1).seq <|
  (bCopy sDen sC sT1 sT2).seq <|
  (bMulConst 5 sC sB sT1).seq <|
  (bCopy sA sT1 sT2 sT3).seq <|
  (bCopy sB sC sT2 sT3).seq (bCmp sT1 sC)

/-- One step of the bit-level arithmetic decoder on `(sNum, sDen)`, pushing next bit onto `sV`.
Requires `sA, sB, sC, sT1, sT2, sT3` empty; restores all 6 scratch stacks to empty. -/
def bArithDecStep : MyBlock :=
  bArithDecPre.seq <|
  Block.ite (·.bit3)
    ((Block.single (.push sV (fun _ => false) .halt)).seq <|
     (bClear sDen).seq <|
     (bRevMove sA sT1).seq <| (bRevMove sT1 sNum).seq <|
     (bRevMove sB sT1).seq (bRevMove sT1 sDen))
    ((Block.single (.push sV (fun _ => true) .halt)).seq <|
     (bSub sA sB sNum sT1).seq <|
     (bMulConst 7 sDen sC sT1).seq <|
     (bRevMove sC sT1).seq (bRevMove sT1 sDen))

lemma run_bArithDecStep (r : MyReg) (S : MyStk)
    (hA : S sA = []) (hB : S sB = []) (hC : S sC = [])
    (hT1 : S sT1 = []) (hT2 : S sT2 = []) (hT3 : S sT3 = []) :
    ∃ b1 b2 b3 : Bool,
      let step := arithDecBitStep (S sNum) (S sDen)
      BlockRun bArithDecStep r S
        { r with flag := false, bit1 := b1, bit2 := b2, bit3 := b3, carry := 0 }
        (Function.update (Function.update (Function.update S sNum step.2.1) sDen step.2.2)
          sV (step.1 :: S sV))
        (48 * max (S sNum).length (S sDen).length + 220) := by
  set xs := S sNum
  set ds := S sDen
  set x12 := mulConstBits 12 0 xs
  set d5 := mulConstBits 5 0 ds
  have hx12_len : x12.length ≤ xs.length + 4 := length_mulConstBits_le 12 (by decide) xs 0 (by decide)
  have hd5_len : d5.length ≤ ds.length + 4 := length_mulConstBits_le 5 (by decide) ds 0 (by decide)
  -- Step 1: sA := x12, sNum := []
  obtain ⟨b1a, b2a, h1⟩ := run_bMulConst 12 (by decide) (src := sNum) (dst := sA) (tmp := sT1)
    (by decide) (by decide) (by decide) r S hA hT1
  let S₁ := Function.update (Function.update S sNum []) sA x12
  have hS₁Den : S₁ sDen = ds := by
    dsimp only [S₁]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  have hS₁C : S₁ sC = [] := by
    dsimp only [S₁]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hC
  have hS₁T1 : S₁ sT1 = [] := by
    dsimp only [S₁]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hT1
  have hS₁T2 : S₁ sT2 = [] := by
    dsimp only [S₁]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hT2
  -- Step 2: sC := ds (preserving sDen)
  obtain ⟨b1b, h2⟩ := run_bCopy (src := sDen) (dst := sC) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { r with flag := false, bit1 := b1a, bit2 := b2a, carry := 0 } S₁ hS₁T1 hS₁T2
  let S₂ := Function.update S₁ sC (S₁ sDen ++ S₁ sC)
  have hS₂C : S₂ sC = ds := by simp [S₂, hS₁Den, hS₁C]
  have hS₂B : S₂ sB = [] := by
    dsimp only [S₂, S₁]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact hB
  have hS₂T1 : S₂ sT1 = [] := by dsimp only [S₂]; rw [Function.update_of_ne (by decide)]; exact hS₁T1
  -- Step 3: sB := d5, sC := []
  obtain ⟨b1c, b2c, h3⟩ := run_bMulConst 5 (by decide) (src := sC) (dst := sB) (tmp := sT1)
    (by decide) (by decide) (by decide)
    { r with flag := false, bit1 := b1b, bit2 := b2a, carry := 0 } S₂ hS₂B hS₂T1
  let S₃ := Function.update (Function.update S₂ sC []) sB (mulConstBits 5 0 (S₂ sC))
  have hS₃A : S₃ sA = x12 := by
    dsimp only [S₃, S₂, S₁]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    simp
  have hS₃B : S₃ sB = d5 := by simp [S₃, hS₂C, d5]
  have hS₃C : S₃ sC = [] := by dsimp only [S₃]; rw [Function.update_of_ne (by decide)]; simp
  have hS₃T1 : S₃ sT1 = [] := by
    dsimp only [S₃]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hS₂T1
  have hS₃T2 : S₃ sT2 = [] := by
    dsimp only [S₃, S₂]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]; exact hS₁T2
  have hS₃T3 : S₃ sT3 = [] := by
    dsimp only [S₃, S₂, S₁]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]
    exact hT3
  -- Step 4: sT1 := x12 (preserving sA)
  obtain ⟨b1d, h4⟩ := run_bCopy (src := sA) (dst := sT1) (t1 := sT2) (t2 := sT3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { r with flag := false, bit1 := b1c, bit2 := b2c, carry := 0 } S₃ hS₃T2 hS₃T3
  let S₄ := Function.update S₃ sT1 (S₃ sA ++ S₃ sT1)
  have hS₄T1 : S₄ sT1 = x12 := by simp [S₄, hS₃A, hS₃T1]
  have hS₄B : S₄ sB = d5 := by dsimp only [S₄]; rw [Function.update_of_ne (by decide)]; exact hS₃B
  have hS₄C : S₄ sC = [] := by dsimp only [S₄]; rw [Function.update_of_ne (by decide)]; exact hS₃C
  have hS₄T2 : S₄ sT2 = [] := by dsimp only [S₄]; rw [Function.update_of_ne (by decide)]; exact hS₃T2
  have hS₄T3 : S₄ sT3 = [] := by dsimp only [S₄]; rw [Function.update_of_ne (by decide)]; exact hS₃T3
  -- Step 5: sC := d5 (preserving sB)
  obtain ⟨b1e, h5⟩ := run_bCopy (src := sB) (dst := sC) (t1 := sT2) (t2 := sT3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { r with flag := false, bit1 := b1d, bit2 := b2c, carry := 0 } S₄ hS₄T2 hS₄T3
  let S₅ := Function.update S₄ sC (S₄ sB ++ S₄ sC)
  have hS₅T1 : S₅ sT1 = x12 := by dsimp only [S₅]; rw [Function.update_of_ne (by decide)]; exact hS₄T1
  have hS₅C : S₅ sC = d5 := by simp [S₅, hS₄B, hS₄C]
  -- Step 6: compare sT1 < sC
  obtain ⟨b1f, b2f, h6⟩ := run_bCmp (a := sT1) (b := sC) (by decide)
    { r with flag := false, bit1 := b1e, bit2 := b2c, carry := 0 } S₅
  let S₆ := Function.update (Function.update S₅ sT1 []) sC []
  have hS₆_eq : S₆ = Function.update (Function.update (Function.update S sNum []) sA x12) sB d5 := by
    funext j
    fin_cases j <;> simp [S₆, S₅, S₄, S₃, S₂, S₁, Function.update, Fin.ext_iff, hA, hB, hC, hT1, hT2, hT3,
      hS₁Den, hS₁C, hS₂C, hS₃A, hS₃B, hS₃C, hS₃T1, hS₄B, hS₄C, ds, xs, d5, x12]
  change BlockRun (bCmp sT1 sC) _ S₅ _ S₆ _ at h6
  rw [hS₆_eq] at h6
  let S₆' := Function.update (Function.update (Function.update S sNum []) sA x12) sB d5
  set cmpRes := cmpBitsAux false x12 d5
  have hpre : BlockRun bArithDecPre
      r S { r with flag := false, bit1 := b1f, bit2 := b2f, bit3 := cmpRes, carry := 0 } S₆'
      (30 * max xs.length ds.length + 120) := by
    have ht := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (by simpa [hS₅T1, hS₅C] using h6)))))
    refine ht.mono ?_
    simp only [hS₁Den, hS₂C, hS₃A, hS₄B, hS₅T1, hS₅C]
    change 4 * xs.length + 20 + _ ≤ _
    omega
  -- Branch on cmpRes
  cases hcmp : cmpRes with
  | true =>
      -- True branch: push false to sV, clear sDen, move sA -> sNum, move sB -> sDen
      let r6 := { r with flag := false, bit1 := b1f, bit2 := b2f, bit3 := true, carry := 0 }
      let T1 := Function.update S₆' sV (false :: S₆' sV)
      have hb1 : BlockRun (Block.single (.push sV (fun _ => false) .halt)) r6 S₆' r6 T1 1 :=
        Block.run_single _ r6 S₆' r6 T1 rfl
      have hb2 := run_bClear sDen r6 T1
      let T2 := Function.update T1 sDen []
      obtain ⟨b1g, hb3⟩ := run_bRevMove (src := sA) (dst := sT1) (by decide) { r6 with flag := false } T2
      let T3 := Function.update (Function.update T2 sA []) sT1 ((T2 sA).reverse ++ T2 sT1)
      obtain ⟨b1h, hb4⟩ := run_bRevMove (src := sT1) (dst := sNum) (by decide)
        { r6 with flag := false, bit1 := b1g } T3
      let T4 := Function.update (Function.update T3 sT1 []) sNum ((T3 sT1).reverse ++ T3 sNum)
      obtain ⟨b1i, hb5⟩ := run_bRevMove (src := sB) (dst := sT1) (by decide)
        { r6 with flag := false, bit1 := b1h } T4
      let T5 := Function.update (Function.update T4 sB []) sT1 ((T4 sB).reverse ++ T4 sT1)
      obtain ⟨b1j, hb6⟩ := run_bRevMove (src := sT1) (dst := sDen) (by decide)
        { r6 with flag := false, bit1 := b1i } T5
      have hT1Den : T1 sDen = ds := by
        dsimp only [T1, S₆']; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      have hT2A : T2 sA = x12 := by
        dsimp only [T2, T1, S₆']; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp
      have hT2T1 : T2 sT1 = [] := by
        dsimp only [T2, T1, S₆']; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact hT1
      have hT3T1 : T3 sT1 = x12.reverse := by simp [T3, hT2A, hT2T1]
      have hT4B : T4 sB = d5 := by
        dsimp only [T4, T3, T2, T1, S₆']
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp
      have hT4T1 : T4 sT1 = [] := by dsimp only [T4]; rw [Function.update_of_ne (by decide)]; simp
      have hT5T1 : T5 sT1 = d5.reverse := by simp [T5, hT4B, hT4T1]
      have hfin : Function.update (Function.update T5 sT1 []) sDen ((T5 sT1).reverse ++ T5 sDen) =
          Function.update (Function.update (Function.update S sNum x12) sDen d5) sV (false :: S sV) := by
        funext j
        fin_cases j <;> simp [T5, T4, T3, T2, T1, S₆', Function.update, Fin.ext_iff, hA, hB, hT1,
          hT2A, hT2T1, hT3T1, hT4B, hT4T1, hT5T1]
      rw [hfin] at hb6
      have hbr := Block.run_ite_true (cond := (·.bit3))
        (B₂ := (Block.single (.push sV (fun _ => true) .halt)).seq <|
          (bSub sA sB sNum sT1).seq <|
          (bMulConst 7 sDen sC sT1).seq <|
          (bRevMove sC sT1).seq (bRevMove sT1 sDen))
        (v := r6) (by rfl)
        (hb1.seq (hb2.seq (hb3.seq (hb4.seq (hb5.seq hb6)))))
      have htot := hpre.seq (by simpa [r6, hcmp] using hbr)
      refine ⟨b1j, b2f, true, ?_⟩
      have hstep_eq : arithDecBitStep xs ds = (false, x12, d5) := by
        simp [arithDecBitStep, x12, d5, cmpRes] at hcmp ⊢; simp [hcmp]
      dsimp only
      rw [hstep_eq]
      refine htot.mono ?_
      simp only [hT1Den, hT2A, hT3T1, hT4B, hT5T1, List.length_reverse]
      omega
  | false =>
      -- False branch: push true to sV, sNum := x12 - d5, sC := 7 * sDen, sDen := sC
      let r6 := { r with flag := false, bit1 := b1f, bit2 := b2f, bit3 := false, carry := 0 }
      let T1 := Function.update S₆' sV (true :: S₆' sV)
      have hb1 : BlockRun (Block.single (.push sV (fun _ => true) .halt)) r6 S₆' r6 T1 1 :=
        Block.run_single _ r6 S₆' r6 T1 rfl
      have hT1Num : T1 sNum = [] := by
        dsimp only [T1, S₆']; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp
      have hT1T1 : T1 sT1 = [] := by
        dsimp only [T1, S₆']; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hT1
      have hT1A : T1 sA = x12 := by
        dsimp only [T1, S₆']; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp
      have hT1B : T1 sB = d5 := by dsimp only [T1, S₆']; rw [Function.update_of_ne (by decide)]; simp
      obtain ⟨b1g, b2g, b3g, hb2⟩ := run_bSub (a := sA) (b := sB) (dst := sNum) (tmp := sT1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r6 T1 hT1Num hT1T1
      let T2 := Function.update (Function.update (Function.update T1 sA []) sB []) sNum
        (subBitsAux false (T1 sA) (T1 sB))
      have hT2Den : T2 sDen = ds := by
        dsimp only [T2, T1, S₆']
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]
      have hT2C : T2 sC = [] := by
        dsimp only [T2, T1, S₆']
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact hC
      have hT2T1 : T2 sT1 = [] := by
        dsimp only [T2]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; exact hT1T1
      obtain ⟨b1h, b2h, hb3⟩ := run_bMulConst 7 (by decide) (src := sDen) (dst := sC) (tmp := sT1)
        (by decide) (by decide) (by decide)
        { r6 with flag := false, bit1 := b1g, bit2 := b2g, bit3 := b3g } T2 hT2C hT2T1
      let T3 := Function.update (Function.update T2 sDen []) sC (mulConstBits 7 0 (T2 sDen))
      have hT3C : T3 sC = mulConstBits 7 0 ds := by simp [T3, hT2Den]
      have hT3T1 : T3 sT1 = [] := by
        dsimp only [T3]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hT2T1
      obtain ⟨b1i, hb4⟩ := run_bRevMove (src := sC) (dst := sT1) (by decide)
        { r6 with flag := false, bit1 := b1h, bit2 := b2h, bit3 := b3g, carry := 0 } T3
      let T4 := Function.update (Function.update T3 sC []) sT1 ((T3 sC).reverse ++ T3 sT1)
      have hT4T1 : T4 sT1 = (mulConstBits 7 0 ds).reverse := by simp [T4, hT3C, hT3T1]
      obtain ⟨b1j, hb5⟩ := run_bRevMove (src := sT1) (dst := sDen) (by decide)
        { r6 with flag := false, bit1 := b1i, bit2 := b2h, bit3 := b3g, carry := 0 } T4
      have hT4Den : T4 sDen = [] := by
        dsimp only [T4, T3]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
          Function.update_of_ne (by decide)]; simp
      have hfin : Function.update (Function.update T4 sT1 []) sDen ((T4 sT1).reverse ++ T4 sDen) =
          Function.update (Function.update (Function.update S sNum (subBitsAux false x12 d5))
            sDen (mulConstBits 7 0 ds)) sV (true :: S sV) := by
        rw [hT4T1, hT4Den]
        funext j
        fin_cases j <;> simp [T4, T3, T2, T1, S₆', Function.update, Fin.ext_iff, hA, hB, hC, hT1,
          hT1A, hT1B, hT2Den]
      rw [hfin] at hb5
      have hbr := Block.run_ite_false (cond := (·.bit3))
        (B₁ := (Block.single (.push sV (fun _ => false) .halt)).seq <|
          (bClear sDen).seq <|
          (bRevMove sA sT1).seq <| (bRevMove sT1 sNum).seq <|
          (bRevMove sB sT1).seq (bRevMove sT1 sDen))
        (v := r6) (by rfl)
        (hb1.seq (hb2.seq (hb3.seq (hb4.seq hb5))))
      have htot := hpre.seq (by simpa [r6, hcmp] using hbr)
      refine ⟨b1j, b2h, b3g, ?_⟩
      have hstep_eq : arithDecBitStep xs ds = (true, subBitsAux false x12 d5, mulConstBits 7 0 ds) := by
        simp [arithDecBitStep, x12, d5, cmpRes] at hcmp ⊢; simp [hcmp]
      dsimp only
      rw [hstep_eq]
      have hd7_len : (mulConstBits 7 0 ds).length ≤ ds.length + 4 :=
        length_mulConstBits_le 7 (by decide) ds 0 (by decide)
      refine htot.mono ?_
      simp only [hT1A, hT1B, hT2Den, hT3C, hT4T1, List.length_reverse]
      change 30 * max xs.length ds.length + 120 + _ ≤ 48 * max xs.length ds.length + 220
      omega

lemma length_arithDecBitStep_le (xs ds : List Bool) :
    max (arithDecBitStep xs ds).2.1.length (arithDecBitStep xs ds).2.2.length ≤
      max xs.length ds.length + 4 := by
  have hx12 := length_mulConstBits_le 12 (by decide) xs 0 (by decide)
  have hd5 := length_mulConstBits_le 5 (by decide) ds 0 (by decide)
  have hd7 := length_mulConstBits_le 7 (by decide) ds 0 (by decide)
  unfold arithDecBitStep
  dsimp only
  split_ifs
  · dsimp only; omega
  · dsimp only; rw [length_subBitsAux]; omega

/-- Run `|sCnt|` steps of `bArithDecStep`, accumulating bits onto `sV` in reverse,
then reverse `sV` into forward order. -/
def bArithDecLoop : MyBlock :=
  (Block.whilePeek sCnt (fun r o => { r with flag := o.isSome }) (·.flag)
    ((Block.single (.pop sCnt (fun r _ => r) .halt)).seq bArithDecStep)).seq <|
  (bRevMove sV sT1).seq ((bRevMove sT1 sT2).seq (bRevMove sT2 sV))

lemma run_bArithDecLoop (r : MyReg) (S : MyStk)
    (hV : S sV = [])
    (hA : S sA = []) (hB : S sB = []) (hC : S sC = [])
    (hT1 : S sT1 = []) (hT2 : S sT2 = []) (hT3 : S sT3 = []) :
    ∃ (b1 b2 b3 : Bool) (cf : Fin 16) (numF denF : List Bool),
      numF.length ≤ max (S sNum).length (S sDen).length + 4 * (S sCnt).length ∧
      denF.length ≤ max (S sNum).length (S sDen).length + 4 * (S sCnt).length ∧
      BlockRun bArithDecLoop r S
        { r with flag := false, bit1 := b1, bit2 := b2, bit3 := b3, carry := cf }
        (Function.update (Function.update (Function.update (Function.update S sCnt [])
          sNum numF) sDen denF) sV (arithDecBitLoop (S sCnt).length (S sNum) (S sDen)))
        ((S sCnt).length * (48 * (max (S sNum).length (S sDen).length + 4 * (S sCnt).length) + 222) +
          6 * (S sCnt).length + 4) := by
  have hloop : ∀ (cs : List Bool) (r0 : MyReg) (T : MyStk),
      T sCnt = cs →
      T sA = [] → T sB = [] → T sC = [] → T sT1 = [] → T sT2 = [] → T sT3 = [] →
      ∃ (b1 b2 b3 : Bool) (cf : Fin 16) (numF denF : List Bool),
        numF.length ≤ max (T sNum).length (T sDen).length + 4 * cs.length ∧
        denF.length ≤ max (T sNum).length (T sDen).length + 4 * cs.length ∧
        BlockRun
          (Block.whilePeek sCnt (fun r o => { r with flag := o.isSome }) (·.flag)
            ((Block.single (.pop sCnt (fun r _ => r) .halt)).seq bArithDecStep))
          r0 T { r0 with flag := false, bit1 := b1, bit2 := b2, bit3 := b3, carry := cf }
          (Function.update (Function.update (Function.update (Function.update T sCnt [])
            sNum numF) sDen denF) sV ((arithDecBitLoop cs.length (T sNum) (T sDen)).reverse ++ T sV))
          (cs.length * (48 * (max (T sNum).length (T sDen).length + 4 * cs.length) + 222) + 1) := by
    intro cs
    induction cs with
    | nil =>
        intro r0 T hTc _ _ _ _ _ _
        refine ⟨r0.bit1, r0.bit2, r0.bit3, r0.carry, T sNum, T sDen, by simp, by simp, ?_⟩
        have hupd : Function.update (Function.update (Function.update (Function.update T sCnt [])
            sNum (T sNum)) sDen (T sDen)) sV ((arithDecBitLoop 0 (T sNum) (T sDen)).reverse ++ T sV) = T := by
          funext j
          fin_cases j <;> simp [Function.update, Fin.ext_iff, arithDecBitLoop, hTc]
        have hreq :
            { r0 with flag := false, bit1 := r0.bit1, bit2 := r0.bit2, bit3 := r0.bit3, carry := r0.carry } =
            { r0 with flag := false } := by cases r0; rfl
        simp only [List.length_nil, mul_zero, zero_add]
        rw [hupd, hreq]
        simpa [hTc] using Block.run_whilePeek_false (k := sCnt)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := (Block.single (.pop sCnt (fun r _ => r) .halt)).seq bArithDecStep)
          r0 T (by simp [hTc])
    | cons _ cs ih =>
        intro r0 T hTc hTA hTB hTC hTT1 hTT2 hTT3
        let T₁ := Function.update T sCnt cs
        have hpop : BlockRun (Block.single (.pop sCnt (fun r _ => r) .halt))
            { r0 with flag := true } T { r0 with flag := true } T₁ 1 := by
          apply Block.run_single; simp [TM2.stepAux, hTc, T₁]
        have hT₁A : T₁ sA = [] := by dsimp only [T₁]; rw [Function.update_of_ne (by decide)]; exact hTA
        have hT₁B : T₁ sB = [] := by dsimp only [T₁]; rw [Function.update_of_ne (by decide)]; exact hTB
        have hT₁C : T₁ sC = [] := by dsimp only [T₁]; rw [Function.update_of_ne (by decide)]; exact hTC
        have hT₁T1 : T₁ sT1 = [] := by dsimp only [T₁]; rw [Function.update_of_ne (by decide)]; exact hTT1
        have hT₁T2 : T₁ sT2 = [] := by dsimp only [T₁]; rw [Function.update_of_ne (by decide)]; exact hTT2
        have hT₁T3 : T₁ sT3 = [] := by dsimp only [T₁]; rw [Function.update_of_ne (by decide)]; exact hTT3
        have hT₁Num : T₁ sNum = T sNum := Function.update_of_ne (by decide) _ _
        have hT₁Den : T₁ sDen = T sDen := Function.update_of_ne (by decide) _ _
        obtain ⟨b1a, b2a, b3a, hstep1⟩ := run_bArithDecStep { r0 with flag := true } T₁
          hT₁A hT₁B hT₁C hT₁T1 hT₁T2 hT₁T3
        set st := arithDecBitStep (T sNum) (T sDen)
        let T₂ := Function.update (Function.update (Function.update T₁ sNum st.2.1) sDen st.2.2)
          sV (st.1 :: T₁ sV)
        have hT₂c : T₂ sCnt = cs := by
          dsimp only [T₂, T₁]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; simp
        have hT₂A : T₂ sA = [] := by
          dsimp only [T₂]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hT₁A
        have hT₂B : T₂ sB = [] := by
          dsimp only [T₂]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hT₁B
        have hT₂C : T₂ sC = [] := by
          dsimp only [T₂]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hT₁C
        have hT₂T1 : T₂ sT1 = [] := by
          dsimp only [T₂]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hT₁T1
        have hT₂T2 : T₂ sT2 = [] := by
          dsimp only [T₂]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hT₁T2
        have hT₂T3 : T₂ sT3 = [] := by
          dsimp only [T₂]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide)]; exact hT₁T3
        have hT₂Num : T₂ sNum = st.2.1 := by
          dsimp only [T₂]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp
        have hT₂Den : T₂ sDen = st.2.2 := by
          dsimp only [T₂]; rw [Function.update_of_ne (by decide)]; simp
        obtain ⟨b1, b2, b3, cf, numF, denF, hnl, hdl, hrest⟩ :=
          ih { r0 with flag := false, bit1 := b1a, bit2 := b2a, bit3 := b3a, carry := 0 } T₂
            hT₂c hT₂A hT₂B hT₂C hT₂T1 hT₂T2 hT₂T3
        have hupd : Function.update (Function.update (Function.update (Function.update T₂ sCnt [])
            sNum numF) sDen denF) sV ((arithDecBitLoop cs.length (T₂ sNum) (T₂ sDen)).reverse ++ T₂ sV) =
            Function.update (Function.update (Function.update (Function.update T sCnt [])
              sNum numF) sDen denF) sV ((arithDecBitLoop (cs.length + 1) (T sNum) (T sDen)).reverse ++ T sV) := by
          funext j
          fin_cases j <;> simp [T₂, T₁, Function.update, Fin.ext_iff, hT₂Num, hT₂Den, arithDecBitLoop, st,
            List.reverse_cons]
        rw [hupd] at hrest
        have hbody : BlockRun ((Block.single (.pop sCnt (fun r _ => r) .halt)).seq bArithDecStep)
            { r0 with flag := true } T
            { r0 with flag := false, bit1 := b1a, bit2 := b2a, bit3 := b3a, carry := 0 } T₂
            (1 + (48 * max (T sNum).length (T sDen).length + 220)) := by
          simpa [hT₁Num, hT₁Den, T₂, st] using hpop.seq hstep1
        have hstep := Block.run_whilePeek_step (k := sCnt)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := (Block.single (.pop sCnt (fun r _ => r) .halt)).seq bArithDecStep)
          (v := r0) (S := T) (by simp [hTc]) (by simpa [hTc] using hbody) hrest
        have hm : max st.2.1.length st.2.2.length ≤ max (T sNum).length (T sDen).length + 4 :=
          length_arithDecBitStep_le (T sNum) (T sDen)
        rw [hT₂Num, hT₂Den] at hnl hdl hstep
        refine ⟨b1, b2, b3, cf, numF, denF, ?_, ?_, hstep.mono ?_⟩
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]
          have h1 : cs.length * (48 * (max st.2.1.length st.2.2.length + 4 * cs.length) + 222) ≤
              cs.length * (48 * (max (T sNum).length (T sDen).length + 4 * (cs.length + 1)) + 222) := by
            apply Nat.mul_le_mul_left
            omega
          have h2 : 48 * max (T sNum).length (T sDen).length + 222 ≤
              48 * (max (T sNum).length (T sDen).length + 4 * (cs.length + 1)) + 222 := by omega
          calc 1 + (48 * max (T sNum).length (T sDen).length + 220) + 1 +
                (cs.length * (48 * (max st.2.1.length st.2.2.length + 4 * cs.length) + 222) + 1)
              ≤ (48 * (max (T sNum).length (T sDen).length + 4 * (cs.length + 1)) + 222) +
                (cs.length * (48 * (max (T sNum).length (T sDen).length + 4 * (cs.length + 1)) + 222) + 1) := by omega
            _ = (cs.length + 1) * (48 * (max (T sNum).length (T sDen).length + 4 * (cs.length + 1)) + 222) + 1 := by ring
  obtain ⟨b1a, b2, b3, cf, numF, denF, hnl, hdl, h1⟩ :=
    hloop (S sCnt) r S rfl hA hB hC hT1 hT2 hT3
  let S₁ := Function.update (Function.update (Function.update (Function.update S sCnt [])
    sNum numF) sDen denF) sV ((arithDecBitLoop (S sCnt).length (S sNum) (S sDen)).reverse ++ S sV)
  have hS₁V : S₁ sV = (arithDecBitLoop (S sCnt).length (S sNum) (S sDen)).reverse := by
    simp [S₁, hV]
  have hlenV : ∀ k xs ds, (arithDecBitLoop k xs ds).length = k := by
    intro k; induction k with
    | zero => intros; rfl
    | succ k ih => intros; simp [arithDecBitLoop, ih]
  obtain ⟨b1b, h2⟩ := run_bRevMove (src := sV) (dst := sT1) (by decide)
    { r with flag := false, bit1 := b1a, bit2 := b2, bit3 := b3, carry := cf } S₁
  let S₂ := Function.update (Function.update S₁ sV []) sT1 ((S₁ sV).reverse ++ S₁ sT1)
  have hS₁T1 : S₁ sT1 = [] := by
    dsimp only [S₁]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hT1
  have hS₂T1 : S₂ sT1 = arithDecBitLoop (S sCnt).length (S sNum) (S sDen) := by
    simp [S₂, hS₁V, hS₁T1]
  obtain ⟨b1c, h3⟩ := run_bRevMove (src := sT1) (dst := sT2) (by decide)
    { r with flag := false, bit1 := b1b, bit2 := b2, bit3 := b3, carry := cf } S₂
  let S₃ := Function.update (Function.update S₂ sT1 []) sT2 ((S₂ sT1).reverse ++ S₂ sT2)
  have hS₂T2 : S₂ sT2 = [] := by
    dsimp only [S₂, S₁]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hT2
  have hS₃T2 : S₃ sT2 = (arithDecBitLoop (S sCnt).length (S sNum) (S sDen)).reverse := by
    simp [S₃, hS₂T1, hS₂T2]
  obtain ⟨b1, h4⟩ := run_bRevMove (src := sT2) (dst := sV) (by decide)
    { r with flag := false, bit1 := b1c, bit2 := b2, bit3 := b3, carry := cf } S₃
  have hfinal : Function.update (Function.update S₃ sT2 []) sV ((S₃ sT2).reverse ++ S₃ sV) =
      Function.update (Function.update (Function.update (Function.update S sCnt [])
        sNum numF) sDen denF) sV (arithDecBitLoop (S sCnt).length (S sNum) (S sDen)) := by
    funext j
    fin_cases j <;> simp [S₃, S₂, S₁, Function.update, Fin.ext_iff, hT1, hT2, hV, hS₁V, hS₁T1, hS₂T1, hS₂T2, hS₃T2]
  rw [hfinal] at h4
  refine ⟨b1, b2, b3, cf, numF, denF, hnl, hdl, (h1.seq (h2.seq (h3.seq h4))).mono ?_⟩
  simp only [hS₁V, hS₂T1, hS₃T2, List.length_reverse, hlenV]
  omega

/-- Pure bit-level XOR of two lists (stops when the first list ends, padding the second with false). -/
def xorPad : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: as, bs => xor a (bs.headD false) :: xorPad as bs.tail

lemma xorPad_eq_zipWith {xs ys : List Bool} (h : xs.length = ys.length) :
    xorPad xs ys = List.zipWith xor xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp at h ⊢; rfl
  | cons a as ih =>
      cases ys with
      | nil => simp at h
      | cons b bs => simp [xorPad, ih (by simp at h; omega)]

lemma length_xorPad (xs ys : List Bool) : (xorPad xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih => simp [xorPad, ih]

/-- Compute `sCurF := xorPad (S sCurR) (S sZ)`, preserving `sCurR, sZ`,
using empty `sCurF, sA, sB, sT1, sT2`. -/
def bXorRow : MyBlock :=
  (bCopy sCurR sA sT1 sT2).seq <|
  (bCopy sZ sB sT1 sT2).seq <|
  (Block.whilePeek sA (fun r o => { r with flag := o.isSome }) (·.flag)
    (Block.single (.pop sA (fun r o => { r with bit1 := o.getD false })
      (.pop sB (fun r o => { r with bit2 := o.getD false })
        (.push sT1 (fun r => xor r.bit1 r.bit2) .halt))))).seq <|
  (bClear sB).seq (bRevMove sT1 sCurF)

lemma run_bXorRow (r : MyReg) (S : MyStk)
    (hCurF : S sCurF = []) (hA : S sA = []) (hB : S sB = [])
    (hT1 : S sT1 = []) (hT2 : S sT2 = []) :
    ∃ b1 b2 : Bool,
      BlockRun bXorRow r S { r with flag := false, bit1 := b1, bit2 := b2 }
        (Function.update S sCurF (xorPad (S sCurR) (S sZ)))
        (10 * (S sCurR).length + 8 * (S sZ).length + 10) := by
  obtain ⟨b1a, h1⟩ := run_bCopy (src := sCurR) (dst := sA) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r S hT1 hT2
  let S₁ := Function.update S sA (S sCurR ++ S sA)
  have hS₁T1 : S₁ sT1 = [] := by dsimp only [S₁]; rw [Function.update_of_ne (by decide)]; exact hT1
  have hS₁T2 : S₁ sT2 = [] := by dsimp only [S₁]; rw [Function.update_of_ne (by decide)]; exact hT2
  have hS₁Z : S₁ sZ = S sZ := Function.update_of_ne (by decide) _ _
  obtain ⟨b1b, h2⟩ := run_bCopy (src := sZ) (dst := sB) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { r with flag := false, bit1 := b1a } S₁ hS₁T1 hS₁T2
  let S₂ := Function.update S₁ sB (S₁ sZ ++ S₁ sB)
  have hS₂A : S₂ sA = S sCurR := by dsimp only [S₂, S₁]; rw [Function.update_of_ne (by decide)]; simp [hA]
  have hS₂B : S₂ sB = S sZ := by simp [S₂, hS₁Z, S₁, Function.update_of_ne (by decide : sB ≠ sA), hB]
  have hS₂T1 : S₂ sT1 = [] := by dsimp only [S₂]; rw [Function.update_of_ne (by decide)]; exact hS₁T1
  have hloop : ∀ (xs : List Bool) (r0 : MyReg) (T : MyStk), T sA = xs →
      ∃ b1 b2 : Bool,
        BlockRun
          (Block.whilePeek sA (fun r o => { r with flag := o.isSome }) (·.flag)
            (Block.single (.pop sA (fun r o => { r with bit1 := o.getD false })
              (.pop sB (fun r o => { r with bit2 := o.getD false })
                (.push sT1 (fun r => xor r.bit1 r.bit2) .halt)))))
          r0 T { r0 with flag := false, bit1 := b1, bit2 := b2 }
          (Function.update (Function.update (Function.update T sA []) sB ((T sB).drop xs.length))
            sT1 ((xorPad xs (T sB)).reverse ++ T sT1))
          (2 * xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro r0 T hTA
        refine ⟨r0.bit1, r0.bit2, ?_⟩
        have hupd : Function.update (Function.update (Function.update T sA []) sB ((T sB).drop 0))
            sT1 ((xorPad [] (T sB)).reverse ++ T sT1) = T := by
          funext j
          fin_cases j <;> simp [Function.update, Fin.ext_iff, xorPad, hTA]
        simp only [List.length_nil]
        rw [hupd]
        simpa [hTA] using Block.run_whilePeek_false (k := sA)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := Block.single (.pop sA (fun r o => { r with bit1 := o.getD false })
            (.pop sB (fun r o => { r with bit2 := o.getD false })
              (.push sT1 (fun r => xor r.bit1 r.bit2) .halt))))
          r0 T (by simp [hTA])
    | cons a as ih =>
        intro r0 T hTA
        let bb := (T sB).headD false
        let T₁ := Function.update (Function.update (Function.update T sA as) sB (T sB).tail)
          sT1 (xor a bb :: T sT1)
        have hbody : BlockRun
            (Block.single (.pop sA (fun r o => { r with bit1 := o.getD false })
              (.pop sB (fun r o => { r with bit2 := o.getD false })
                (.push sT1 (fun r => xor r.bit1 r.bit2) .halt))))
            { r0 with flag := true } T { r0 with flag := true, bit1 := a, bit2 := bb } T₁ 1 := by
          apply Block.run_single
          have hhb : (T sB).head?.getD false = bb := by cases h : T sB <;> simp [bb, h]
          simp [TM2.stepAux, hTA, hhb, T₁, Function.update_of_ne (by decide : sB ≠ sA),
            Function.update_of_ne (by decide : sT1 ≠ sA), Function.update_of_ne (by decide : sT1 ≠ sB)]
        have hT₁A : T₁ sA = as := by
          dsimp only [T₁]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; simp
        have hT₁B : T₁ sB = (T sB).tail := by dsimp only [T₁]; rw [Function.update_of_ne (by decide)]; simp
        have hT₁T1 : T₁ sT1 = xor a bb :: T sT1 := by simp [T₁]
        obtain ⟨b1, b2, hrest⟩ := ih { r0 with flag := true, bit1 := a, bit2 := bb } T₁ hT₁A
        have hdrop : (T sB).tail.drop as.length = (T sB).drop (as.length + 1) := by
          cases T sB <;> simp
        have hupd : Function.update (Function.update (Function.update T₁ sA []) sB ((T₁ sB).drop as.length))
            sT1 ((xorPad as (T₁ sB)).reverse ++ T₁ sT1) =
            Function.update (Function.update (Function.update T sA []) sB ((T sB).drop (as.length + 1)))
              sT1 ((xorPad (a :: as) (T sB)).reverse ++ T sT1) := by
          funext j
          fin_cases j <;> simp [T₁, Function.update, Fin.ext_iff, hT₁B, hT₁T1, hdrop, xorPad, bb, List.reverse_cons]
        rw [hupd] at hrest
        have hstep := Block.run_whilePeek_step (k := sA)
          (setFlag := fun r o => { r with flag := o.isSome }) (getFlag := (·.flag))
          (body := Block.single (.pop sA (fun r o => { r with bit1 := o.getD false })
            (.pop sB (fun r o => { r with bit2 := o.getD false })
              (.push sT1 (fun r => xor r.bit1 r.bit2) .halt))))
          (v := r0) (S := T) (by simp [hTA]) (by simpa [hTA] using hbody) hrest
        exact ⟨b1, b2, hstep.mono (by simp; omega)⟩
  obtain ⟨b1c, b2, h3⟩ := hloop (S sCurR) { r with flag := false, bit1 := b1b } S₂ hS₂A
  let S₃ := Function.update (Function.update (Function.update S₂ sA []) sB ((S₂ sB).drop (S sCurR).length))
    sT1 ((xorPad (S sCurR) (S₂ sB)).reverse ++ S₂ sT1)
  have h4 := run_bClear sB { r with flag := false, bit1 := b1c, bit2 := b2 } S₃
  let S₄ := Function.update S₃ sB []
  have hS₃B_len : (S₃ sB).length ≤ (S sZ).length := by
    have : S₃ sB = (S sZ).drop (S sCurR).length := by
      dsimp only [S₃]; rw [Function.update_of_ne (by decide)]; simp [hS₂B]
    rw [this]; simp
  have hS₄T1 : S₄ sT1 = (xorPad (S sCurR) (S sZ)).reverse := by
    dsimp only [S₄, S₃]; rw [Function.update_of_ne (by decide)]; simp [hS₂B, hS₂T1]
  obtain ⟨b1, h5⟩ := run_bRevMove (src := sT1) (dst := sCurF) (by decide)
    { r with flag := false, bit1 := b1c, bit2 := b2 } S₄
  have hfinal : Function.update (Function.update S₄ sT1 []) sCurF ((S₄ sT1).reverse ++ S₄ sCurF) =
      Function.update S sCurF (xorPad (S sCurR) (S sZ)) := by
    funext j
    fin_cases j <;> simp [S₄, S₃, S₂, S₁, Function.update, Fin.ext_iff, hCurF, hA, hB, hT1, hS₂B, hS₂T1, hS₄T1]
  rw [hfinal] at h5
  refine ⟨b1, b2, (h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono ?_⟩
  simp only [hS₁Z, hS₄T1, List.length_reverse, length_xorPad]
  omega

end ArithAndXorBlocks

/-! ## Section 4a: Exact Functional Spec `F_spec`, Pure Math Correctness, `bPrep`, and `bFinish` -/

section SpecAndPrepFinish

/-- Pure functional specification of the main row loop. -/
def rowLoopSpec (R : List Bool × List Bool → Bool)
    (m : ℕ) (x z : List Bool) (s t : Bool) :
    ℕ → List Bool → List Bool → List Bool × List Bool
  | 0, _, _ => ([], [])
  | k + 1, ws, vs =>
      let r_cur := takePad m ws
      let f_cur := xorPad r_cur z
      let r1 := R (x, r_cur)
      let r2 := R (x, f_cur)
      let vi := vs.headD false
      let bi := decide (vi = (if r1 = r2 then t else decide (r2 = s)))
      let chosen := if bi then f_cur else r_cur
      let rest := rowLoopSpec R m x z s t k (ws.drop m) vs.tail
      (chosen ++ rest.1, bi :: rest.2)

lemma length_rowLoopSpec (R : List Bool × List Bool → Bool) (m : ℕ) (x z : List Bool) (s t : Bool) :
    ∀ (k : ℕ) (ws vs : List Bool),
      (rowLoopSpec R m x z s t k ws vs).1.length = k * m ∧
      (rowLoopSpec R m x z s t k ws vs).2.length = k
  | 0, _, _ => by simp [rowLoopSpec]
  | k + 1, ws, vs => by
      have ih := length_rowLoopSpec R m x z s t k (ws.drop m) vs.tail
      simp only [rowLoopSpec, List.length_append, List.length_cons, ih.1, ih.2]
      have hch : (if decide (vs.headD false = if R (x, takePad m ws) = R (x, xorPad (takePad m ws) z) then t
          else decide (R (x, xorPad (takePad m ws) z) = s)) = true
          then xorPad (takePad m ws) z else takePad m ws).length = m := by
        split_ifs <;> simp [length_xorPad, length_takePad]
      rw [hch]
      exact ⟨by ring, trivial⟩

/-- The total polytime decoder function `F` witnessing `H2`. -/
def F_spec (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (inp : List Bool × List Bool) : List Bool :=
  let n := inp.1.length
  let m := p.eval n
  let l := 2 * (n + m + 2)
  let k := 60 * l
  let w := inp.2
  let s := w.headD false
  let t := w.tail.headD false
  let w1 := w.drop 2
  let x := takePad n w1
  let w2 := w1.drop n
  let z := takePad m w2
  let w3 := w2.drop m
  let cBits := takePad (59 * l) w3
  let w4 := w3.drop (59 * l)
  let vBits := arithDecBitLoop k cBits (List.replicate (59 * l) false ++ [true])
  let res := rowLoopSpec R m x z s t k w4 vBits
  res.1 ++ res.2

lemma count_ofFn_eq_card {k : ℕ} (v : Fin k → Bool) :
    (List.ofFn v).count true = (Finset.univ.filter fun i : Fin k => v i = true).card := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.ofFn_succ, List.count_cons, ih]
      have hcard : (Finset.univ.filter fun i : Fin (k + 1) => v i = true).card =
          (if v 0 = true then 1 else 0) +
          (Finset.univ.filter fun i : Fin k => v i.succ = true).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      rw [hcard]
      cases v 0 <;> simp <;> omega

lemma length_flatten_ofFn {k m : ℕ} (r : Fin k → Fin m → Bool) :
    ((List.ofFn fun i : Fin k => List.ofFn (r i)).flatten).length = m * k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn, ih]
      ring

lemma xorPad_ofFn {m : ℕ} (a z : Fin m → Bool) :
    xorPad (List.ofFn a) (List.ofFn z) = List.ofFn (fun j : Fin m => xor (a j) (z j)) := by
  induction m with
  | zero => simp [xorPad]
  | succ m ih =>
      simp only [List.ofFn_succ, xorPad, List.headD_cons, List.tail_cons, ih]

lemma rowLoopSpec_ofFn (R : List Bool × List Bool → Bool) {n m : ℕ}
    (x : Fin n → Bool) (z : Fin m → Bool) (s t : Bool) :
    ∀ {k : ℕ} (r : Fin k → Fin m → Bool) (v : Fin k → Bool),
      let flip := fun a : Fin m → Bool => fun j => xor (a j) (z j)
      let P := fun a : Fin m → Bool => R (List.ofFn x, List.ofFn a)
      let b := fun i : Fin k => decide (v i = (if P (r i) = P (flip (r i)) then t
        else decide (P (flip (r i)) = s)))
      rowLoopSpec R m (List.ofFn x) (List.ofFn z) s t k
        ((List.ofFn fun i : Fin k => List.ofFn (r i)).flatten) (List.ofFn v) =
        ((List.ofFn fun i : Fin k => List.ofFn (if b i then flip (r i) else r i)).flatten,
         List.ofFn b)
  | 0, r, v => by simp [rowLoopSpec]
  | k + 1, r, v => by
      dsimp only
      rw [List.ofFn_succ (f := fun i : Fin (k + 1) => List.ofFn (r i)), List.flatten_cons,
        List.ofFn_succ (f := v)]
      have htake : takePad m (List.ofFn (r 0) ++ (List.ofFn fun i : Fin k => List.ofFn (r i.succ)).flatten) =
          List.ofFn (r 0) := by
        rw [takePad_eq_take (by simp), List.take_left' (by simp)]
      have hdrop : (List.ofFn (r 0) ++ (List.ofFn fun i : Fin k => List.ofFn (r i.succ)).flatten).drop m =
          (List.ofFn fun i : Fin k => List.ofFn (r i.succ)).flatten := by
        rw [List.drop_left' (by simp)]
      simp only [rowLoopSpec, htake, hdrop, xorPad_ofFn, List.headD_cons, List.tail_cons]
      have ih := rowLoopSpec_ofFn R x z s t (fun i : Fin k => r i.succ) (fun i : Fin k => v i.succ)
      dsimp only at ih
      rw [ih]
      rw [List.ofFn_succ (f := fun i : Fin (k + 1) => List.ofFn (if decide (v i = _) then _ else _)),
        List.flatten_cons, List.ofFn_succ (f := fun i : Fin (k + 1) => decide (v i = _))]
      congr 1
      · congr 1
        split_ifs <;> rfl

/-- Pure mathematical correctness of `F_spec` for every valid tuple `(n, x, z, s, t, r, v)`. -/
theorem F_spec_correct (p : Polynomial ℕ) (R : List Bool × List Bool → Bool) (n : ℕ) :
    let m := p.eval n
    let l := 2 * (n + m + 2)
    let k := 60 * l
    let H := Finset.univ.filter (fun v : Fin k → Bool =>
      35 * l ≤ (Finset.univ.filter fun i => v i = true).card)
    ∀ (x : Fin n → Bool) (z : Fin m → Bool) (s t : Bool)
      (r : Fin k → Fin m → Bool) (v : Fin k → Bool), v ∈ H →
    let flip := fun a : Fin m → Bool => fun j => xor (a j) (z j)
    let P := fun a : Fin m → Bool => R (List.ofFn x, List.ofFn a)
    let b := fun i => decide (v i = (if P (r i) = P (flip (r i)) then t
      else decide (P (flip (r i)) = s)))
    ∃ w : List Bool, w.length = m * k + (n + m + 2) + 59 * l ∧
      F_spec p R (List.replicate n false, w) =
        (List.ofFn fun i => List.ofFn (if b i then flip (r i) else r i)).flatten ++ List.ofFn b := by
  intro m l k H x z s t r v hv
  have hwt : 35 * l ≤ (List.ofFn v).count true := by
    rw [count_ofFn_eq_card]
    exact (Finset.mem_filter.mp hv).2
  obtain ⟨c, hc_lt, hc_dec⟩ := arith_exists_code l (List.ofFn v) (by rw [List.length_ofFn]) hwt
  let cBits := bitsOfNatLen (59 * l) c
  let rFlat := (List.ofFn fun i : Fin k => List.ofFn (r i)).flatten
  let w := [s, t] ++ List.ofFn x ++ List.ofFn z ++ cBits ++ rFlat
  refine ⟨w, ?_, ?_⟩
  · simp only [w, List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
      cBits, length_bitsOfNatLen, rFlat, length_flatten_ofFn]
    omega
  · unfold F_spec
    simp only [List.length_replicate]
    have hw_drop2 : w.drop 2 = List.ofFn x ++ (List.ofFn z ++ (cBits ++ rFlat)) := by
      change ([s, t] ++ List.ofFn x ++ List.ofFn z ++ cBits ++ rFlat).drop 2 = _
      simp only [List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero,
        List.append_assoc]
    have hw_s : w.headD false = s := by simp [w]
    have hw_t : w.tail.headD false = t := by simp [w]
    have hx_pad : takePad n (w.drop 2) = List.ofFn x := by
      rw [hw_drop2, takePad_eq_take (by simp), List.take_left' (by simp)]
    have hw2 : (w.drop 2).drop n = List.ofFn z ++ (cBits ++ rFlat) := by
      rw [hw_drop2, List.drop_left' (by simp)]
    have hz_pad : takePad m ((w.drop 2).drop n) = List.ofFn z := by
      rw [hw2, takePad_eq_take (by simp), List.take_left' (by simp)]
    have hw3 : ((w.drop 2).drop n).drop m = cBits ++ rFlat := by
      rw [hw2, List.drop_left' (by simp)]
    have hc_pad : takePad (59 * l) (((w.drop 2).drop n).drop m) = cBits := by
      rw [hw3, takePad_eq_take (by simp [cBits, length_bitsOfNatLen]),
        List.take_left' (by simp [cBits, length_bitsOfNatLen])]
    have hw4 : (((w.drop 2).drop n).drop m).drop (59 * l) = rFlat := by
      rw [hw3, List.drop_left' (by simp [cBits, length_bitsOfNatLen])]
    have hv_dec : arithDecBitLoop k cBits (List.replicate (59 * l) false ++ [true]) = List.ofFn v := by
      rw [arithDecBitLoop_eq, natOfBits_bitsOfNatLen (59 * l) c hc_lt, natOfBits_pow2]
      exact hc_dec
    change (rowLoopSpec R m (takePad n (w.drop 2)) (takePad m ((w.drop 2).drop n))
        (w.headD false) (w.tail.headD false) k
        ((((w.drop 2).drop n).drop m).drop (59 * l))
        (arithDecBitLoop k (takePad (59 * l) (((w.drop 2).drop n).drop m))
          (List.replicate (59 * l) false ++ [true]))).1 ++
      (rowLoopSpec R m (takePad n (w.drop 2)) (takePad m ((w.drop 2).drop n))
        (w.headD false) (w.tail.headD false) k
        ((((w.drop 2).drop n).drop m).drop (59 * l))
        (arithDecBitLoop k (takePad (59 * l) (((w.drop 2).drop n).drop m))
          (List.replicate (59 * l) false ++ [true]))).2 = _
    rw [hw_s, hw_t, hx_pad, hz_pad, hc_pad, hw4, hv_dec]
    rw [rowLoopSpec_ofFn R x z s t r v]

/-- Phase 1–2: parse `(xs, w)` and compute unary `sM` (len `m`), `sL` (len `l`), `sK` (len `k`). -/
def bPrepDims (p : Polynomial ℕ) : MyBlock :=
  let coeffs := (List.range (p.natDegree + 1)).map p.coeff
  bParseXs.seq <| bParseW.seq <|
  (bEvalHorner coeffs).seq <|
  (bCopy sN sL sT1 sT2).seq <| (bCopy sM sL sT1 sT2).seq <| (bPushFalse sL 2).seq <|
  (bCopy sL sT3 sT1 sT2).seq <| (bRevMove sT3 sL).seq <|
  (bScaleCopy 60 sL sK sT1 sT2)

/-- Phase 3: unpack `s, t`, `x` (into `sEncX`), `z` (into `sZ`), `cBits` (into `sNum`), and `2^(59*l)` (into `sDen`). -/
def bUnpackW : MyBlock :=
  (Block.single (.pop sW (fun r o => { r with sBit := o.getD false })
    (.pop sW (fun r o => { r with tBit := o.getD false }) .halt))).seq <|
  (bCopy sN sCnt sT1 sT2).seq <| (bMoveN sCnt sW sT1).seq <| (bRevMove sT1 sT2).seq <|
  (bEncodeDelimitList sT2 sEncX sT1).seq <|
  (bCopy sM sCnt sT1 sT2).seq <| (bMoveN sCnt sW sT1).seq <| (bRevMove sT1 sZ).seq <|
  (bScaleCopy 59 sL sCnt sT1 sT2).seq <| (bMoveN sCnt sW sT1).seq <| (bRevMove sT1 sNum).seq <|
  (Block.single (.push sDen (fun _ => true) .halt)).seq <|
  (bScaleCopy 59 sL sCnt sT1 sT2).seq (bPushFalseN sCnt sDen)

/-- Phase 4: decode `k` bits of `v` into `sV` via arithmetic decoding. -/
def bPrepArith : MyBlock :=
  (bCopy sK sCnt sT1 sT2).seq bArithDecLoop

/-- Phase 1–4 combined preparation block (pure `MyBlock`). -/
def bPrep (p : Polynomial ℕ) : MyBlock :=
  (bPrepDims p).seq (bUnpackW.seq bPrepArith)

/-- Helper: clean empty stack function with only `sIn = s`. -/
def initMyStk (s : List Bool) : MyStk :=
  Function.update (fun _ => []) sIn s

/-- Helper: clean empty stack function with only `sOut = s`. -/
def haltMyStk (s : List Bool) : MyStk :=
  Function.update (fun _ => []) sOut s

/-- Phase 6 finishing block (pure `MyBlock`): reverses `sOutB` and `sOutR` into `rows ++ bs`,
encodes via `bitEncode` onto `sOut`, clears all other stacks, and resets registers to `default`. -/
def bFinish : MyBlock :=
  (bRevMove sOutB sT1).seq <|
  (bRevMove sOutR sT1).seq <|
  (bEncodeList sT1 sOut sT2).seq <|
  (bClear sW).seq <| (bClear sN).seq <| (bClear sM).seq <| (bClear sL).seq <|
  (bClear sEncX).seq <| (bClear sZ).seq <| (bClear sNum).seq <| (bClear sDen).seq <|
  (bClear sV).seq <|
  Block.single (.load (fun _ => default) .halt)

lemma run_bFinish (r : MyReg) (S : MyStk)
    (hIn : S sIn = []) (hOut : S sOut = []) (hK : S sK = [])
    (hCurR : S sCurR = []) (hCurF : S sCurF = [])
    (hCnt : S sCnt = []) (hCnt2 : S sCnt2 = [])
    (hA : S sA = []) (hB : S sB = []) (hC : S sC = [])
    (hT1 : S sT1 = []) (hT2 : S sT2 = []) (hT3 : S sT3 = []) :
    BlockRun bFinish r S default (haltMyStk (BitstringEncoding.bitEncode ((S sOutR).reverse ++ (S sOutB).reverse)))
      (6 * (S sOutR).length + 6 * (S sOutB).length +
       2 * ((S sW).length + (S sN).length + (S sM).length + (S sL).length +
            (S sEncX).length + (S sZ).length + (S sNum).length + (S sDen).length + (S sV).length) + 20) := by
  obtain ⟨b1a, h1⟩ := run_bRevMove (src := sOutB) (dst := sT1) (by decide) r S
  let S₁ := Function.update (Function.update S sOutB []) sT1 ((S sOutB).reverse ++ S sT1)
  have hS₁OutR : S₁ sOutR = S sOutR := by
    dsimp only [S₁]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  obtain ⟨b1b, h2⟩ := run_bRevMove (src := sOutR) (dst := sT1) (by decide)
    { r with flag := false, bit1 := b1a } S₁
  let S₂ := Function.update (Function.update S₁ sOutR []) sT1 ((S₁ sOutR).reverse ++ S₁ sT1)
  have hS₂T1 : S₂ sT1 = (S sOutR).reverse ++ (S sOutB).reverse := by
    simp [S₂, S₁, Function.update, Fin.ext_iff, hS₁OutR, hT1]
  have hS₂T2 : S₂ sT2 = [] := by
    dsimp only [S₂, S₁]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), Function.update_of_ne (by decide)]; exact hT2
  obtain ⟨b1c, h3⟩ := run_bEncodeList (src := sT1) (dst := sOut) (tmp := sT2)
    (by decide) (by decide) (by decide) { r with flag := false, bit1 := b1b } S₂ hS₂T2
  let S₃ := Function.update (Function.update S₂ sT1 []) sOut (BitstringEncoding.bitEncode (S₂ sT1) ++ S₂ sOut)
  have hc1 := run_bClear sW { r with flag := false, bit1 := b1c } S₃
  let S₄ := Function.update S₃ sW []
  have hc2 := run_bClear sN { r with flag := false, bit1 := b1c } S₄
  let S₅ := Function.update S₄ sN []
  have hc3 := run_bClear sM { r with flag := false, bit1 := b1c } S₅
  let S₆ := Function.update S₅ sM []
  have hc4 := run_bClear sL { r with flag := false, bit1 := b1c } S₆
  let S₇ := Function.update S₆ sL []
  have hc5 := run_bClear sEncX { r with flag := false, bit1 := b1c } S₇
  let S₈ := Function.update S₇ sEncX []
  have hc6 := run_bClear sZ { r with flag := false, bit1 := b1c } S₈
  let S₉ := Function.update S₈ sZ []
  have hc7 := run_bClear sNum { r with flag := false, bit1 := b1c } S₉
  let S₁₀ := Function.update S₉ sNum []
  have hc8 := run_bClear sDen { r with flag := false, bit1 := b1c } S₁₀
  let S₁₁ := Function.update S₁₀ sDen []
  have hc9 := run_bClear sV { r with flag := false, bit1 := b1c } S₁₁
  let S₁₂ := Function.update S₁₁ sV []
  have hS₁₂_eq : S₁₂ = haltMyStk (BitstringEncoding.bitEncode ((S sOutR).reverse ++ (S sOutB).reverse)) := by
    funext j
    fin_cases j <;> simp [S₁₂, S₁₁, S₁₀, S₉, S₈, S₇, S₆, S₅, S₄, S₃, S₂, S₁, haltMyStk,
      Function.update, Fin.ext_iff, hIn, hOut, hK, hCurR, hCurF, hCnt, hCnt2, hA, hB, hC,
      hT1, hT2, hT3, hS₁OutR, hS₂T1]
  have hrst : BlockRun (Block.single (.load (fun _ => default) .halt))
      { r with flag := false, bit1 := b1c } S₁₂ default
      (haltMyStk (BitstringEncoding.bitEncode ((S sOutR).reverse ++ (S sOutB).reverse))) 1 := by
    rw [← hS₁₂_eq]
    exact Block.run_single _ _ S₁₂ default S₁₂ rfl
  have htot := h1.seq (h2.seq (h3.seq (hc1.seq (hc2.seq (hc3.seq (hc4.seq (hc5.seq (hc6.seq
    (hc7.seq (hc8.seq (hc9.seq hrst)))))))))))
  refine htot.mono ?_
  have hlen3 : S₃ sW = S sW ∧ S₄ sN = S sN ∧ S₅ sM = S sM ∧ S₆ sL = S sL ∧
      S₇ sEncX = S sEncX ∧ S₈ sZ = S sZ ∧ S₉ sNum = S sNum ∧ S₁₀ sDen = S sDen ∧ S₁₁ sV = S sV := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [S₁₁, S₁₀, S₉, S₈, S₇, S₆, S₅, S₄, S₃, S₂, S₁, Function.update, Fin.ext_iff]
  simp only [hS₁OutR, hS₂T1, List.length_append, List.length_reverse, hlen3.1, hlen3.2.1,
    hlen3.2.2.1, hlen3.2.2.2.1, hlen3.2.2.2.2.1, hlen3.2.2.2.2.2.1, hlen3.2.2.2.2.2.2.1,
    hlen3.2.2.2.2.2.2.2.1, hlen3.2.2.2.2.2.2.2.2]
  omega

lemma run_bPrepDims (p : Polynomial ℕ) (xs w : List Bool) :
    let n := xs.length
    let m := p.eval n
    let l := 2 * (n + m + 2)
    let k := 60 * l
    let coeffs := (List.range (p.natDegree + 1)).map p.coeff
    ∃ (b1 : Bool) (uM uL uK : List Bool),
      uM.length = m ∧ uL.length = l ∧ uK.length = k ∧
      BlockRun (bPrepDims p) default (initMyStk (BitstringEncoding.bitEncode (xs, w)))
        { (default : MyReg) with flag := false, bit1 := b1 }
        (Function.update (Function.update (Function.update (Function.update (Function.update
          (fun _ => []) sW w) sN (List.replicate n false)) sM uM) sL uL) sK uK)
        (2 * n + 4 * w.length + (polyEvalHorner coeffs).eval n + 15 * n + 15 * m + 380 * l + 240) := by
  intro n m l k coeffs
  let S0 := initMyStk (BitstringEncoding.bitEncode (xs, w))
  have hS0In : S0 sIn = BitstringEncoding.delimit (BitstringEncoding.bitEncode xs) ++
      BitstringEncoding.bitEncode w := by
    simp [S0, initMyStk]; rfl
  have h1 := run_bParseXs xs (BitstringEncoding.bitEncode w) default S0 hS0In
  let S1 := Function.update (Function.update S0 sIn (BitstringEncoding.bitEncode w)) sN
    (List.replicate n false ++ S0 sN)
  have hS1In : S1 sIn = BitstringEncoding.bitEncode w := by
    simp [S1, Function.update, Fin.ext_iff]
  have hS1T1 : S1 sT1 = [] := by simp [S1, S0, initMyStk, Function.update, Fin.ext_iff]
  have hS1W : S1 sW = [] := by simp [S1, S0, initMyStk, Function.update, Fin.ext_iff]
  obtain ⟨b1a, h2⟩ := run_bParseW w { (default : MyReg) with flag := false } S1 hS1In hS1T1 hS1W
  let S2 := Function.update (Function.update S1 sIn []) sW w
  have hS2N : S2 sN = List.replicate n false := by
    simp [S2, S1, S0, initMyStk, Function.update, Fin.ext_iff]
  have hS2_emp : S2 sM = [] ∧ S2 sCnt = [] ∧ S2 sT1 = [] ∧ S2 sT2 = [] ∧ S2 sT3 = [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [S2, S1, S0, initMyStk, Function.update, Fin.ext_iff]
  obtain ⟨b1b, uM, huMlen, h3⟩ := run_bEvalHorner coeffs
    { (default : MyReg) with flag := false, bit1 := b1a } S2
    hS2_emp.1 hS2_emp.2.1 hS2_emp.2.2.1 hS2_emp.2.2.2.1 hS2_emp.2.2.2.2
  rw [hS2N, List.length_replicate, evalHorner_eq_eval] at huMlen
  let S3 := Function.update S2 sM uM
  have hS3T1 : S3 sT1 = [] := by simp [S3, Function.update, Fin.ext_iff, hS2_emp.2.2.1]
  have hS3T2 : S3 sT2 = [] := by simp [S3, Function.update, Fin.ext_iff, hS2_emp.2.2.2.1]
  obtain ⟨b1c, h4⟩ := run_bCopy (src := sN) (dst := sL) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { (default : MyReg) with flag := false, bit1 := b1b } S3 hS3T1 hS3T2
  let S4 := Function.update S3 sL (S3 sN ++ S3 sL)
  have hS4T1 : S4 sT1 = [] := by simp [S4, Function.update, Fin.ext_iff, hS3T1]
  have hS4T2 : S4 sT2 = [] := by simp [S4, Function.update, Fin.ext_iff, hS3T2]
  obtain ⟨b1d, h5⟩ := run_bCopy (src := sM) (dst := sL) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { (default : MyReg) with flag := false, bit1 := b1c } S4 hS4T1 hS4T2
  let S5 := Function.update S4 sL (S4 sM ++ S4 sL)
  have h6 := run_bPushFalse sL 2 { (default : MyReg) with flag := false, bit1 := b1d } S5
  let S6 := Function.update S5 sL (List.replicate 2 false ++ S5 sL)
  have hS6T1 : S6 sT1 = [] := by simp [S6, S5, Function.update, Fin.ext_iff, hS4T1]
  have hS6T2 : S6 sT2 = [] := by simp [S6, S5, Function.update, Fin.ext_iff, hS4T2]
  obtain ⟨b1e, h7⟩ := run_bCopy (src := sL) (dst := sT3) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { (default : MyReg) with flag := false, bit1 := b1d } S6 hS6T1 hS6T2
  let S7 := Function.update S6 sT3 (S6 sL ++ S6 sT3)
  obtain ⟨b1f, h8⟩ := run_bRevMove (src := sT3) (dst := sL) (by decide)
    { (default : MyReg) with flag := false, bit1 := b1e } S7
  let S8 := Function.update (Function.update S7 sT3 []) sL ((S7 sT3).reverse ++ S7 sL)
  have hS8T1 : S8 sT1 = [] := by simp [S8, S7, Function.update, Fin.ext_iff, hS6T1]
  have hS8T2 : S8 sT2 = [] := by simp [S8, S7, Function.update, Fin.ext_iff, hS6T2]
  obtain ⟨b1g, uK, huKlen, h9⟩ := run_bScaleCopy 60 (src := sL) (dst := sK) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { (default : MyReg) with flag := false, bit1 := b1f } S8 hS8T1 hS8T2
  have hS3N : S3 sN = List.replicate n false := by simp [S3, Function.update, Fin.ext_iff, hS2N]
  have hS3L : S3 sL = [] := by simp [S3, S2, S1, S0, initMyStk, Function.update, Fin.ext_iff]
  have hS4M : S4 sM = uM := by simp [S4, S3, Function.update, Fin.ext_iff]
  have hS6L_len : (S6 sL).length = n + m + 2 := by
    have hS4L : S4 sL = List.replicate n false := by simp [S4, hS3N, hS3L]
    have hS5L : S5 sL = uM ++ List.replicate n false := by simp [S5, hS4M, hS4L]
    have : S6 sL = List.replicate 2 false ++ (uM ++ List.replicate n false) := by
      simp [S6, hS5L]
    rw [this]; simp [huMlen]; omega
  have hS7T3 : S7 sT3 = S6 sL := by
    have hS6T3 : S6 sT3 = [] := by simp [S6, S5, S4, S3, Function.update, Fin.ext_iff, hS2_emp.2.2.2.2]
    simp [S7, Function.update_self, hS6T3]
  have hS8L_len : (S8 sL).length = l := by
    have hS7L : S7 sL = S6 sL := by simp [S7, Function.update, Fin.ext_iff]
    have : S8 sL = (S6 sL).reverse ++ S6 sL := by simp [S8, hS7T3, hS7L]
    rw [this]; simp [hS6L_len, l]; omega
  have hS8K : S8 sK = [] := by
    simp [S8, S7, S6, S5, S4, S3, S2, S1, S0, initMyStk, Function.update, Fin.ext_iff]
  have hfin : Function.update S8 sK uK =
      Function.update (Function.update (Function.update (Function.update (Function.update
        (fun _ => []) sW w) sN (List.replicate n false)) sM uM) sL (S8 sL)) sK uK := by
    funext j
    fin_cases j <;> simp [S8, S7, S6, S5, S4, S3, S2, S1, S0, initMyStk, Function.update,
      Fin.ext_iff, hS2N]
  rw [hfin] at h9
  have htot := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq h9)))))))
  refine ⟨b1g, uM, S8 sL, uK, huMlen, hS8L_len, ?_, htot.mono ?_⟩
  · rw [huKlen, hS8L_len, hS8K, List.length_nil, add_zero]
  · simp only [hS2N, List.length_replicate, hS3N, hS4M, huMlen, hS7T3, hS6L_len, hS8L_len]
    omega

lemma run_bUnpackW (r : MyReg) (S : MyStk)
    (w uN uM uL uK : List Bool)
    (hS : S = Function.update (Function.update (Function.update (Function.update (Function.update
      (fun _ => []) sW w) sN uN) sM uM) sL uL) sK uK) :
    let n := uN.length
    let m := uM.length
    let l := uL.length
    let s := w.headD false
    let t := w.tail.headD false
    let w1 := w.drop 2
    let x := takePad n w1
    let w2 := w1.drop n
    let z := takePad m w2
    let w3 := w2.drop m
    let cBits := takePad (59 * l) w3
    let w4 := w3.drop (59 * l)
    ∃ b1 : Bool,
      BlockRun bUnpackW r S { r with flag := false, bit1 := b1, sBit := s, tBit := t }
        (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update
            (fun _ => []) sW w4) sN uN) sM uM) sL uL) sK uK)
            sEncX (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)))
            sZ z) sNum cBits) sDen (List.replicate (59 * l) false ++ [true]))
        (14 * n + 10 * m + 1100 * l + 400) := by
  intro n m l s t w1 x w2 z w3 cBits w4
  let r1 := { r with sBit := s, tBit := t }
  let S1 := Function.update S sW w1
  have hpopST : BlockRun
      (Block.single (.pop sW (fun r o => { r with sBit := o.getD false })
        (.pop sW (fun r o => { r with tBit := o.getD false }) .halt)))
      r S r1 S1 1 := by
    apply Block.run_single
    have hSW : S sW = w := by simp [hS, Function.update, Fin.ext_iff]
    cases w with
    | nil => simp [TM2.stepAux, hSW, r1, S1, s, t, w1, Function.update_self, Function.update_idem]
    | cons a tl =>
        cases tl <;> simp [TM2.stepAux, hSW, r1, S1, s, t, w1, Function.update_self, Function.update_idem]
  -- Unpack x -> sEncX
  have hS1_e : S1 sT1 = [] ∧ S1 sT2 = [] ∧ S1 sCnt = [] ∧ S1 sEncX = [] ∧ S1 sZ = [] ∧
      S1 sNum = [] ∧ S1 sDen = [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [S1, hS, Function.update, Fin.ext_iff]
  obtain ⟨b1a, h2⟩ := run_bCopy (src := sN) (dst := sCnt) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r1 S1 hS1_e.1 hS1_e.2.1
  let S2 := Function.update S1 sCnt (S1 sN ++ S1 sCnt)
  obtain ⟨b1b, h3⟩ := run_bMoveN (cnt := sCnt) (src := sW) (dst := sT1)
    (by decide) (by decide) (by decide) { r1 with flag := false, bit1 := b1a } S2
  let S3 := Function.update (Function.update (Function.update S2 sCnt []) sW ((S2 sW).drop (S2 sCnt).length))
    sT1 ((takePad (S2 sCnt).length (S2 sW)).reverse ++ S2 sT1)
  obtain ⟨b1c, h4⟩ := run_bRevMove (src := sT1) (dst := sT2) (by decide)
    { r1 with flag := false, bit1 := b1b } S3
  let S4 := Function.update (Function.update S3 sT1 []) sT2 ((S3 sT1).reverse ++ S3 sT2)
  have hS4T1 : S4 sT1 = [] := by simp [S4, Function.update, Fin.ext_iff]
  obtain ⟨b1d, h5⟩ := run_bEncodeDelimitList (src := sT2) (dst := sEncX) (tmp := sT1)
    (by decide) (by decide) (by decide) { r1 with flag := false, bit1 := b1c } S4 hS4T1
  let S5 := Function.update (Function.update S4 sT2 []) sEncX
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode (S4 sT2)) ++ S4 sEncX)
  -- Simplify S5 cleanly
  have hS1N : S1 sN = uN := by simp [S1, hS, Function.update, Fin.ext_iff]
  have hS2Cnt : S2 sCnt = uN := by simp [S2, hS1N, hS1_e.2.2.1]
  have hS2W : S2 sW = w1 := by simp [S2, S1, Function.update, Fin.ext_iff]
  have hS3T1 : S3 sT1 = x.reverse := by
    have hS2T1 : S2 sT1 = [] := by simp [S2, Function.update, Fin.ext_iff, hS1_e.1]
    simp [S3, hS2Cnt, hS2W, hS2T1, x, n]
  have hS4T2 : S4 sT2 = x := by
    have hS3T2 : S3 sT2 = [] := by simp [S3, S2, Function.update, Fin.ext_iff, hS1_e.2.1]
    simp [S4, hS3T1, hS3T2]
  have hS5_eq : S5 = Function.update (Function.update S sW w2) sEncX
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)) := by
    funext j
    fin_cases j <;> simp [S5, Function.update, Fin.ext_iff, hS4T2]
    all_goals simp [S4, S3, S2, S1, hS, Function.update, Fin.ext_iff, hS2Cnt, hS2W, w2, n]
  change BlockRun _ _ S4 _ S5 _ at h5
  rw [hS5_eq] at h5
  let S5' := Function.update (Function.update S sW w2) sEncX
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode x))
  -- Unpack z -> sZ
  have hS5'T1 : S5' sT1 = [] := by simp [S5', hS, Function.update, Fin.ext_iff]
  have hS5'T2 : S5' sT2 = [] := by simp [S5', hS, Function.update, Fin.ext_iff]
  obtain ⟨b1e, h6⟩ := run_bCopy (src := sM) (dst := sCnt) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { r1 with flag := false, bit1 := b1d } S5' hS5'T1 hS5'T2
  let S6 := Function.update S5' sCnt (S5' sM ++ S5' sCnt)
  obtain ⟨b1f, h7⟩ := run_bMoveN (cnt := sCnt) (src := sW) (dst := sT1)
    (by decide) (by decide) (by decide) { r1 with flag := false, bit1 := b1e } S6
  let S7 := Function.update (Function.update (Function.update S6 sCnt []) sW ((S6 sW).drop (S6 sCnt).length))
    sT1 ((takePad (S6 sCnt).length (S6 sW)).reverse ++ S6 sT1)
  obtain ⟨b1g, h8⟩ := run_bRevMove (src := sT1) (dst := sZ) (by decide)
    { r1 with flag := false, bit1 := b1f } S7
  let S8 := Function.update (Function.update S7 sT1 []) sZ ((S7 sT1).reverse ++ S7 sZ)
  have hS5'M : S5' sM = uM := by simp [S5', hS, Function.update, Fin.ext_iff]
  have hS6Cnt : S6 sCnt = uM := by simp [S6, S5', hS, Function.update, Fin.ext_iff]
  have hS6W : S6 sW = w2 := by simp [S6, S5', Function.update, Fin.ext_iff]
  have hS7T1 : S7 sT1 = z.reverse := by
    have hS6T1 : S6 sT1 = [] := by simp [S6, Function.update, Fin.ext_iff, hS5'T1]
    simp [S7, hS6Cnt, hS6W, hS6T1, z, m]
  have hS8_eq : S8 = Function.update (Function.update (Function.update S sW w3) sEncX
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode x))) sZ z := by
    funext j
    fin_cases j <;> simp [S8, Function.update, Fin.ext_iff, hS7T1]
    all_goals simp [S7, S6, S5', hS, Function.update, Fin.ext_iff, hS6Cnt, hS6W, w3, m]
  change BlockRun _ _ S7 _ S8 _ at h8
  rw [hS8_eq] at h8
  let S8' := Function.update (Function.update (Function.update S sW w3) sEncX
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode x))) sZ z
  -- Unpack cBits -> sNum
  have hS8'T1 : S8' sT1 = [] := by simp [S8', hS, Function.update, Fin.ext_iff]
  have hS8'T2 : S8' sT2 = [] := by simp [S8', hS, Function.update, Fin.ext_iff]
  obtain ⟨b1h, uC1, huC1len, h9⟩ := run_bScaleCopy 59 (src := sL) (dst := sCnt) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { r1 with flag := false, bit1 := b1g } S8' hS8'T1 hS8'T2
  let S9 := Function.update S8' sCnt uC1
  obtain ⟨b1i, h10⟩ := run_bMoveN (cnt := sCnt) (src := sW) (dst := sT1)
    (by decide) (by decide) (by decide) { r1 with flag := false, bit1 := b1h } S9
  let S10 := Function.update (Function.update (Function.update S9 sCnt []) sW ((S9 sW).drop (S9 sCnt).length))
    sT1 ((takePad (S9 sCnt).length (S9 sW)).reverse ++ S9 sT1)
  obtain ⟨b1j, h11⟩ := run_bRevMove (src := sT1) (dst := sNum) (by decide)
    { r1 with flag := false, bit1 := b1i } S10
  let S11 := Function.update (Function.update S10 sT1 []) sNum ((S10 sT1).reverse ++ S10 sNum)
  have hS8'L : S8' sL = uL := by simp [S8', hS, Function.update, Fin.ext_iff]
  have hS8'Cnt : S8' sCnt = [] := by simp [S8', hS, Function.update, Fin.ext_iff]
  have huC1 : uC1.length = 59 * l := by rw [huC1len, hS8'L, hS8'Cnt, List.length_nil, add_zero]
  have hS9Cnt : S9 sCnt = uC1 := by simp [S9]
  have hS9W : S9 sW = w3 := by simp [S9, S8', Function.update, Fin.ext_iff]
  have hS10T1 : S10 sT1 = cBits.reverse := by
    have hS9T1 : S9 sT1 = [] := by simp [S9, Function.update, Fin.ext_iff, hS8'T1]
    simp [S10, hS9Cnt, hS9W, hS9T1, huC1, cBits]
  have hS11_eq : S11 = Function.update (Function.update (Function.update (Function.update S sW w4) sEncX
      (BitstringEncoding.delimit (BitstringEncoding.bitEncode x))) sZ z) sNum cBits := by
    funext j
    fin_cases j <;> simp [S11, Function.update, Fin.ext_iff, hS10T1]
    all_goals simp [S10, S9, S8', hS, Function.update, Fin.ext_iff, hS9Cnt, hS9W, huC1, w4]
  change BlockRun _ _ S10 _ S11 _ at h11
  rw [hS11_eq] at h11
  let S11' := Function.update (Function.update (Function.update (Function.update S sW w4) sEncX
    (BitstringEncoding.delimit (BitstringEncoding.bitEncode x))) sZ z) sNum cBits
  -- Initialize sDen := replicate (59*l) false ++ [true]
  let S12 := Function.update S11' sDen [true]
  have h12 : BlockRun (Block.single (.push sDen (fun _ => true) .halt))
      { r1 with flag := false, bit1 := b1j } S11' { r1 with flag := false, bit1 := b1j } S12 1 := by
    apply Block.run_single
    have hS11'Den : S11' sDen = [] := by simp [S11', hS, Function.update, Fin.ext_iff]
    simp [TM2.stepAux, hS11'Den, S12]
  have hS12T1 : S12 sT1 = [] := by simp [S12, S11', hS, Function.update, Fin.ext_iff]
  have hS12T2 : S12 sT2 = [] := by simp [S12, S11', hS, Function.update, Fin.ext_iff]
  obtain ⟨b1k, uC2, huC2len, h13⟩ := run_bScaleCopy 59 (src := sL) (dst := sCnt) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { r1 with flag := false, bit1 := b1j } S12 hS12T1 hS12T2
  let S13 := Function.update S12 sCnt uC2
  have h14 := run_bPushFalseN (cnt := sCnt) (dst := sDen) (by decide)
    { r1 with flag := false, bit1 := b1k } S13
  have hS12L : S12 sL = uL := by simp [S12, S11', hS, Function.update, Fin.ext_iff]
  have hS12Cnt : S12 sCnt = [] := by simp [S12, S11', hS, Function.update, Fin.ext_iff]
  have huC2 : uC2.length = 59 * l := by rw [huC2len, hS12L, hS12Cnt, List.length_nil, add_zero]
  have hS13Cnt : S13 sCnt = uC2 := by simp [S13]
  have hS13Den : S13 sDen = [true] := by simp [S13, S12, Function.update, Fin.ext_iff]
  have hfin : Function.update (Function.update S13 sCnt []) sDen
      (List.replicate (S13 sCnt).length false ++ S13 sDen) =
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update
          (fun _ => []) sW w4) sN uN) sM uM) sL uL) sK uK)
          sEncX (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)))
          sZ z) sNum cBits) sDen (List.replicate (59 * l) false ++ [true]) := by
    rw [hS13Cnt, huC2, hS13Den]
    funext j
    fin_cases j <;> simp [S13, S12, S11', hS, Function.update, Fin.ext_iff]
  rw [hfin] at h14
  have htot := hpopST.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq
    (h9.seq (h10.seq (h11.seq (h12.seq (h13.seq h14))))))))))))
  refine ⟨b1k, htot.mono ?_⟩
  have hS8'L_len : (S8' sL).length = l := by rw [hS8'L]
  have hS12L_len : (S12 sL).length = l := by rw [hS12L]
  simp only [hS1N, hS2Cnt, hS3T1, hS4T2, hS5'M, hS6Cnt, hS7T1, hS8'L_len, hS9Cnt, hS10T1,
    hS12L_len, hS13Cnt, huC1, huC2, List.length_reverse, length_takePad, x, z, cBits, n, m, l]
  omega

end SpecAndPrepFinish

/-! ## Section 4b: Combined Oracle Machine `bFull`, Polytime Proof, and Main Theorem `H2` -/

section FullMachine

lemma run_bPrep (p : Polynomial ℕ) (xs w : List Bool) :
    let n := xs.length
    let m := p.eval n
    let l := 2 * (n + m + 2)
    let k := 60 * l
    let s := w.headD false
    let t := w.tail.headD false
    let w1 := w.drop 2
    let x := takePad n w1
    let w2 := w1.drop n
    let z := takePad m w2
    let w3 := w2.drop m
    let cBits := takePad (59 * l) w3
    let w4 := w3.drop (59 * l)
    let vBits := arithDecBitLoop k cBits (List.replicate (59 * l) false ++ [true])
    let coeffs := (List.range (p.natDegree + 1)).map p.coeff
    ∃ (rP : MyReg) (uM uL uK numF denF : List Bool),
      rP.sBit = s ∧ rP.tBit = t ∧
      uM.length = m ∧ uL.length = l ∧ uK.length = k ∧
      numF.length ≤ 59 * l + 1 + 4 * k ∧ denF.length ≤ 59 * l + 1 + 4 * k ∧
      BlockRun (bPrep p) default (initMyStk (BitstringEncoding.bitEncode (xs, w))) rP
        (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update (Function.update
            (fun _ => []) sW w4) sN (List.replicate n false)) sM uM) sL uL) sK uK)
            sEncX (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)))
            sZ z) sNum numF) sDen denF) sV vBits)
        (4 * w.length + (polyEvalHorner coeffs).eval n + 35 * n + 30 * m + 1550 * l +
          k * (48 * (59 * l + 1 + 4 * k) + 235) + 700) := by
  intro n m l k s t w1 x w2 z w3 cBits w4 vBits coeffs
  obtain ⟨b1a, uM, uL, uK, huM, huL, huK, h1⟩ := run_bPrepDims p xs w
  let S1 := Function.update (Function.update (Function.update (Function.update (Function.update
    (fun _ => []) sW w) sN (List.replicate n false)) sM uM) sL uL) sK uK
  obtain ⟨b1b, h2⟩ := run_bUnpackW { (default : MyReg) with flag := false, bit1 := b1a } S1
    w (List.replicate n false) uM uL uK rfl
  simp only [List.length_replicate, huM, huL] at h2
  let S2 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update
      (fun _ => []) sW w4) sN (List.replicate n false)) sM uM) sL uL) sK uK)
      sEncX (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)))
      sZ z) sNum cBits) sDen (List.replicate (59 * l) false ++ [true])
  have hS2_e : S2 sT1 = [] ∧ S2 sT2 = [] := by
    refine ⟨?_, ?_⟩ <;> simp [S2, Function.update, Fin.ext_iff]
  obtain ⟨b1c, h3⟩ := run_bCopy (src := sK) (dst := sCnt) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { (default : MyReg) with flag := false, bit1 := b1b, sBit := s, tBit := t } S2 hS2_e.1 hS2_e.2
  let S3 := Function.update S2 sCnt (S2 sK ++ S2 sCnt)
  have hS3_e : S3 sV = [] ∧ S3 sA = [] ∧ S3 sB = [] ∧ S3 sC = [] ∧
      S3 sT1 = [] ∧ S3 sT2 = [] ∧ S3 sT3 = [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [S3, S2, Function.update, Fin.ext_iff]
  obtain ⟨b1d, b2d, b3d, cfd, numF, denF, hnl, hdl, h4⟩ := run_bArithDecLoop
    { (default : MyReg) with flag := false, bit1 := b1c, sBit := s, tBit := t } S3
    hS3_e.1 hS3_e.2.1 hS3_e.2.2.1 hS3_e.2.2.2.1 hS3_e.2.2.2.2.1 hS3_e.2.2.2.2.2.1 hS3_e.2.2.2.2.2.2
  have hS2K : S2 sK = uK := by simp [S2, Function.update, Fin.ext_iff]
  have hS3Cnt : S3 sCnt = uK := by simp [S3, S2, Function.update, Fin.ext_iff]
  have hS3Num : S3 sNum = cBits := by simp [S3, S2, Function.update, Fin.ext_iff]
  have hS3Den : S3 sDen = List.replicate (59 * l) false ++ [true] := by
    simp [S3, S2, Function.update, Fin.ext_iff]
  have hmax3 : max (S3 sNum).length (S3 sDen).length = 59 * l + 1 := by
    rw [hS3Num, hS3Den, length_takePad, List.length_append, List.length_replicate,
      List.length_singleton]
    omega
  have hfin : Function.update (Function.update (Function.update (Function.update S3 sCnt [])
      sNum numF) sDen denF) sV (arithDecBitLoop (S3 sCnt).length (S3 sNum) (S3 sDen)) =
      Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update (Function.update (Function.update
          (fun _ => []) sW w4) sN (List.replicate n false)) sM uM) sL uL) sK uK)
          sEncX (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)))
          sZ z) sNum numF) sDen denF) sV vBits := by
    rw [hS3Cnt, huK, hS3Num, hS3Den]
    funext j
    fin_cases j <;> simp [S3, S2, Function.update, Fin.ext_iff, vBits, k, l, m, n]
  rw [hfin] at h4
  have htot := h1.seq (h2.seq (h3.seq h4))
  let rFinal : MyReg :=
    { (default : MyReg) with
      flag := false, bit1 := b1d, bit2 := b2d, bit3 := b3d,
      sBit := s, tBit := t, carry := cfd }
  refine ⟨rFinal, uM, uL, uK, numF, denF, rfl, rfl, huM, huL, huK,
    ?_, ?_, htot.mono ?_⟩
  · rw [hmax3, hS3Cnt, huK] at hnl; exact hnl
  · rw [hmax3, hS3Cnt, huK] at hdl; exact hdl
  · rw [hS2K, hS3Cnt, huK, hmax3]
    have hlin : ∀ (A B : ℕ), B = A + 13 * k →
        2 * n + 4 * w.length + (polyEvalHorner coeffs).eval n + 15 * n + 15 * m +
          380 * l + 240 +
          ((14 * n + 10 * m + 1100 * l + 400) +
           ((6 * k + 3) + (A + 6 * k + 4))) ≤
        4 * w.length + (polyEvalHorner coeffs).eval n + 35 * n + 30 * m + 1550 * l +
          B + 700 := by
      intro A B hB; omega
    have hB : k * (48 * (59 * l + 1 + 4 * k) + 235) =
        k * (48 * (59 * l + 1 + 4 * k) + 222) + 13 * k := by ring
    exact hlin _ _ hB

/-- Empty stack assignment for an oracle machine `M`. -/
def emptyRStk (M : FinTM2) : ∀ k : M.K, List (M.Γ k) := fun _ => []

lemma initList_stk_eq (M : FinTM2) (s : List (M.Γ M.k₀)) :
    (initList M s).stk = Function.update (emptyRStk M) M.k₀ s := by
  funext k
  by_cases h : k = M.k₀
  · subst h; simp [initList, Function.update]
  · simp [initList, emptyRStk, Function.update, h]

lemma haltList_stk_eq (M : FinTM2) (s : List (M.Γ M.k₁)) :
    (haltList M s).stk = Function.update (emptyRStk M) M.k₁ s := by
  funext k
  by_cases h : k = M.k₁
  · subst h; simp [haltList, Function.update]
  · simp [haltList, emptyRStk, Function.update, h]

section OracleSubroutine

variable {R : List Bool × List Bool → Bool}
variable (M_R : TM2ComputableInPolyTime
  (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool)
  (BitstringEncoding.bitEncode : Bool → List Bool) R)

abbrev CBlock := Block (MyK ⊕ M_R.tm.K) (Sum.elim MyΓ M_R.tm.Γ) (MyReg × M_R.tm.σ)

/-- Move `sB` (in forward order) onto `Sum.inr M_R.tm.k₀` mapped by `inputAlphabet.invFun`. -/
def bPushToOracleIn : CBlock M_R :=
  (liftBlockL M_R.tm (bRevMove sB sT1)).seq <|
    Block.whilePeek (Sum.inl sT1)
      (fun s o => ({ s.1 with flag := o.isSome }, s.2)) (fun s => s.1.flag)
      (Block.single (.pop (Sum.inl sT1)
        (fun s o => ({ s.1 with bit1 := o.getD false }, s.2))
        (.push (Sum.inr M_R.tm.k₀) (fun s => M_R.inputAlphabet.invFun s.1.bit1) .halt)))

lemma run_bPushToOracleIn (r : MyReg) (v₂ : M_R.tm.σ) (S : MyStk) (hT1 : S sT1 = []) :
    ∃ b1 : Bool,
      BlockRun (bPushToOracleIn M_R) (r, v₂) (combineStk S (emptyRStk M_R.tm))
        ({ r with flag := false, bit1 := b1 }, v₂)
        (combineStk (Function.update S sB [])
          (initList M_R.tm (List.map M_R.inputAlphabet.invFun (S sB))).stk)
        (4 * (S sB).length + 2) := by
  obtain ⟨b1a, h1p⟩ := run_bRevMove (src := sB) (dst := sT1) (by decide) r S
  have h1 := run_liftBlockL M_R.tm (bRevMove sB sT1) _ _ _ _ v₂ (emptyRStk M_R.tm) _ h1p
  let S₁ := Function.update (Function.update S sB []) sT1 ((S sB).reverse ++ S sT1)
  have hloop : ∀ (ys : List Bool) (r0 : MyReg) (T : MyStk) (acc : List (M_R.tm.Γ M_R.tm.k₀)),
      T sT1 = ys →
      ∃ b1 : Bool,
        BlockRun
          (Block.whilePeek (Sum.inl sT1)
            (fun s o => ({ s.1 with flag := o.isSome }, s.2)) (fun s => s.1.flag)
            (Block.single (.pop (Sum.inl sT1)
              (fun s o => ({ s.1 with bit1 := o.getD false }, s.2))
              (.push (Sum.inr M_R.tm.k₀) (fun s => M_R.inputAlphabet.invFun s.1.bit1) .halt))))
          (r0, v₂) (combineStk T (Function.update (emptyRStk M_R.tm) M_R.tm.k₀ acc))
          ({ r0 with flag := false, bit1 := b1 }, v₂)
          (combineStk (Function.update T sT1 [])
            (Function.update (emptyRStk M_R.tm) M_R.tm.k₀ (ys.reverse.map M_R.inputAlphabet.invFun ++ acc)))
          (2 * ys.length + 1) := by
    intro ys
    induction ys with
    | nil =>
        intro r0 T acc hT
        refine ⟨r0.bit1, ?_⟩
        have hupd : Function.update T sT1 [] = T := by
          funext j; by_cases h : j = sT1
          · rw [h]; simp [Function.update, hT]
          · simp [Function.update, h]
        rw [List.reverse_nil, List.map_nil, List.nil_append, hupd]
        simpa [combineStk, hT] using Block.run_whilePeek_false (k := (Sum.inl sT1 : MyK ⊕ M_R.tm.K))
          (setFlag := fun s o => ({ s.1 with flag := o.isSome }, s.2)) (getFlag := fun s => s.1.flag)
          (body := Block.single (.pop (Sum.inl sT1)
            (fun s o => ({ s.1 with bit1 := o.getD false }, s.2))
            (.push (Sum.inr M_R.tm.k₀) (fun s => M_R.inputAlphabet.invFun s.1.bit1) .halt)))
          (r0, v₂) (combineStk T (Function.update (emptyRStk M_R.tm) M_R.tm.k₀ acc)) (by simp [combineStk, hT])
    | cons b bs ih =>
        intro r0 T acc hT
        let T₁ := Function.update T sT1 bs
        let acc₁ := M_R.inputAlphabet.invFun b :: acc
        have hbody : BlockRun
            (Block.single (.pop (Sum.inl sT1)
              (fun s o => ({ s.1 with bit1 := o.getD false }, s.2))
              (.push (Sum.inr M_R.tm.k₀) (fun s => M_R.inputAlphabet.invFun s.1.bit1) .halt)))
            ({ r0 with flag := true }, v₂)
            (combineStk T (Function.update (emptyRStk M_R.tm) M_R.tm.k₀ acc))
            ({ r0 with flag := true, bit1 := b }, v₂)
            (combineStk T₁ (Function.update (emptyRStk M_R.tm) M_R.tm.k₀ acc₁)) 1 := by
          apply Block.run_single
          dsimp only [TM2.stepAux]
          change TM2.Cfg.mk none
            ({ r0 with flag := true, bit1 := (T sT1).head?.getD false }, v₂)
            (Function.update (Function.update (combineStk T (Function.update (emptyRStk M_R.tm) M_R.tm.k₀ acc))
              (Sum.inl sT1) (T sT1).tail) (Sum.inr M_R.tm.k₀)
              (M_R.inputAlphabet.invFun ((T sT1).head?.getD false) ::
                Function.update (combineStk T (Function.update (emptyRStk M_R.tm) M_R.tm.k₀ acc))
                  (Sum.inl sT1) (T sT1).tail (Sum.inr M_R.tm.k₀))) = _
          rw [hT]
          simp only [List.head?_cons, Option.getD_some, List.tail_cons]
          congr 1
          funext j
          cases j with
          | inl a =>
              by_cases h : a = sT1
              · subst h; simp [combineStk, T₁, Function.update]
              · simp [combineStk, T₁, Function.update, h]
          | inr c =>
              by_cases h : c = M_R.tm.k₀
              · subst h; simp [combineStk, acc₁, Function.update]
              · simp [combineStk, Function.update, h]
        obtain ⟨b1, hrest⟩ := ih { r0 with flag := true, bit1 := b } T₁ acc₁ (by simp [T₁])
        have hupd : Function.update T₁ sT1 [] = Function.update T sT1 [] := by
          simp [T₁, Function.update_idem]
        have hacc : bs.reverse.map M_R.inputAlphabet.invFun ++ acc₁ =
            (b :: bs).reverse.map M_R.inputAlphabet.invFun ++ acc := by
          simp [acc₁, List.reverse_cons]
        rw [hupd, hacc] at hrest
        have hstep := Block.run_whilePeek_step (k := (Sum.inl sT1 : MyK ⊕ M_R.tm.K))
          (setFlag := fun s o => ({ s.1 with flag := o.isSome }, s.2)) (getFlag := fun s => s.1.flag)
          (body := Block.single (.pop (Sum.inl sT1)
            (fun s o => ({ s.1 with bit1 := o.getD false }, s.2))
            (.push (Sum.inr M_R.tm.k₀) (fun s => M_R.inputAlphabet.invFun s.1.bit1) .halt)))
          (v := (r0, v₂)) (S := combineStk T (Function.update (emptyRStk M_R.tm) M_R.tm.k₀ acc))
          (by simp [combineStk, hT]) (by simpa [combineStk, hT] using hbody) hrest
        exact ⟨b1, hstep.mono (by simp; omega)⟩
  have hS₁T1 : S₁ sT1 = (S sB).reverse := by simp [S₁, hT1]
  have hemp_upd : emptyRStk M_R.tm = Function.update (emptyRStk M_R.tm) M_R.tm.k₀ [] := by
    funext k; by_cases h : k = M_R.tm.k₀
    · subst h; simp [emptyRStk]
    · simp [emptyRStk, Function.update, h]
  obtain ⟨b1, h2⟩ := hloop (S sB).reverse { r with flag := false, bit1 := b1a } S₁ [] hS₁T1
  rw [← hemp_upd] at h2
  have hS₁fin : Function.update S₁ sT1 [] = Function.update S sB [] := by
    funext j; fin_cases j <;> simp [S₁, Function.update, Fin.ext_iff, hT1]
  rw [hS₁fin, List.reverse_reverse, List.append_nil, ← initList_stk_eq] at h2
  refine ⟨b1, (h1.seq h2).mono ?_⟩
  simp only [List.length_reverse]
  omega

/-- Pop the Boolean result from `Sum.inr M_R.tm.k₁` into `r.flag`, restoring `emptyRStk M_R.tm`. -/
def bPopFromOracleOut : CBlock M_R :=
  Block.single (.pop (Sum.inr M_R.tm.k₁)
    (fun s o => ({ s.1 with flag := (o.map M_R.outputAlphabet).getD false }, s.2)) .halt)

lemma run_bPopFromOracleOut (r : MyReg) (v₂ : M_R.tm.σ) (S : MyStk) (ans : Bool) :
    BlockRun (bPopFromOracleOut M_R) (r, v₂)
      (combineStk S (haltList M_R.tm [M_R.outputAlphabet.invFun ans]).stk)
      ({ r with flag := ans }, v₂) (combineStk S (emptyRStk M_R.tm)) 1 := by
  apply Block.run_single
  dsimp only [TM2.stepAux]
  rw [haltList_stk_eq]
  change TM2.Cfg.mk none
    ({ r with flag := ((Function.update (emptyRStk M_R.tm) M_R.tm.k₁ [M_R.outputAlphabet.invFun ans] M_R.tm.k₁).head?.map M_R.outputAlphabet).getD false }, v₂)
    (Function.update (combineStk S (Function.update (emptyRStk M_R.tm) M_R.tm.k₁ [M_R.outputAlphabet.invFun ans]))
      (Sum.inr M_R.tm.k₁) (Function.update (emptyRStk M_R.tm) M_R.tm.k₁ [M_R.outputAlphabet.invFun ans] M_R.tm.k₁).tail) = _
  rw [Function.update_self, update_combineStk_inr, Function.update_idem]
  simp only [List.head?_cons, Option.map_some, Option.getD_some, List.tail_cons,
    M_R.outputAlphabet.right_inv]
  have h0 : Function.update (emptyRStk M_R.tm) M_R.tm.k₁ [] = emptyRStk M_R.tm := by
    funext k; by_cases h : k = M_R.tm.k₁
    · subst h; simp [emptyRStk]
    · simp [emptyRStk, Function.update, h]
  have hinv : M_R.outputAlphabet (M_R.outputAlphabet.invFun ans) = ans :=
    M_R.outputAlphabet.right_inv ans
  rw [h0, hinv]

/-- Evaluate `R (x, S rowK)` using `sEncX = delimit (bitEncode x)`, placing result in `r.flag`. -/
def bEvalR (rowK : MyK) : CBlock M_R :=
  (liftBlockL M_R.tm ((bCopy rowK sA sT1 sT2).seq
    ((bEncodeList sA sB sT1).seq (bCopy sEncX sB sT1 sT2)))).seq <|
  (bPushToOracleIn M_R).seq <|
  (liftBlockR M_R.tm).seq (bPopFromOracleOut M_R)

lemma run_bEvalR {rowK : MyK}
    (hrA : rowK ≠ sA) (hrB : rowK ≠ sB) (hrT1 : rowK ≠ sT1) (hrT2 : rowK ≠ sT2) (hrX : rowK ≠ sEncX)
    (r : MyReg) (S : MyStk) (x : List Bool)
    (hEncX : S sEncX = BitstringEncoding.delimit (BitstringEncoding.bitEncode x))
    (hA : S sA = []) (hB : S sB = []) (hT1 : S sT1 = []) (hT2 : S sT2 = []) :
    ∃ b1 : Bool,
      BlockRun (bEvalR M_R rowK) (r, M_R.tm.initialState) (combineStk S (emptyRStk M_R.tm))
        ({ r with flag := R (x, S rowK), bit1 := b1 }, M_R.tm.initialState)
        (combineStk S (emptyRStk M_R.tm))
        (22 * (S rowK).length + 60 * x.length + 30 +
          M_R.time.eval (6 * x.length + 1 + 3 * (S rowK).length)) := by
  obtain ⟨b1a, h1⟩ := run_bCopy hrA hrT1 hrT2 (by decide) (by decide) (by decide) r S hT1 hT2
  let S₁ := Function.update S sA (S rowK ++ S sA)
  have hS₁T1 : S₁ sT1 = [] := by simp [S₁, Function.update, Fin.ext_iff, hT1]
  have hS₁A : S₁ sA = S rowK := by simp [S₁, hA]
  obtain ⟨b1b, h2⟩ := run_bEncodeList (src := sA) (dst := sB) (tmp := sT1)
    (by decide) (by decide) (by decide) { r with flag := false, bit1 := b1a } S₁ hS₁T1
  let S₂ := Function.update (Function.update S₁ sA []) sB (BitstringEncoding.bitEncode (S₁ sA) ++ S₁ sB)
  have hS₂T1 : S₂ sT1 = [] := by simp [S₂, Function.update, Fin.ext_iff, hS₁T1]
  have hS₂T2 : S₂ sT2 = [] := by simp [S₂, S₁, Function.update, Fin.ext_iff, hT2]
  have hS₂X : S₂ sEncX = BitstringEncoding.delimit (BitstringEncoding.bitEncode x) := by
    simp [S₂, S₁, Function.update, Fin.ext_iff, hEncX]
  obtain ⟨b1c, h3⟩ := run_bCopy (src := sEncX) (dst := sB) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    { r with flag := false, bit1 := b1b } S₂ hS₂T1 hS₂T2
  let S₃ := Function.update S₂ sB (S₂ sEncX ++ S₂ sB)
  have hS₃_eq : S₃ = Function.update S sB (BitstringEncoding.bitEncode (x, S rowK)) := by
    funext j
    by_cases h1 : j = sB
    · rw [h1]
      have hS₁B : S₁ sB = [] := by simp [S₁, Function.update, Fin.ext_iff, hB]
      have hS₃B : S₃ sB = S₂ sEncX ++ S₂ sB := Function.update_self _ _ _
      rw [hS₃B, hS₂X]
      simp [S₂, hS₁A, hS₁B]
      rfl
    · by_cases h2 : j = sA
      · rw [h2]; simp [S₃, S₂, Function.update, Fin.ext_iff, hA]
      · simp [S₃, S₂, S₁, Function.update, h1, h2]
  have hprep_p := h1.seq (h2.seq h3)
  change BlockRun _ _ _ _ S₃ _ at hprep_p
  rw [hS₃_eq] at hprep_p
  let S₃' := Function.update S sB (BitstringEncoding.bitEncode (x, S rowK))
  have hprep := run_liftBlockL M_R.tm _ _ _ _ _ M_R.tm.initialState (emptyRStk M_R.tm) _ hprep_p
  have hS₃'T1 : S₃' sT1 = [] := by simp [S₃', Function.update, Fin.ext_iff, hT1]
  have hS₃'B : S₃' sB = BitstringEncoding.bitEncode (x, S rowK) := by simp [S₃']
  obtain ⟨b1d, hpush⟩ := run_bPushToOracleIn M_R { r with flag := false, bit1 := b1c }
    M_R.tm.initialState S₃' hS₃'T1
  have hS₃'clr : Function.update S₃' sB [] = S := by
    funext j; by_cases h : j = sB
    · rw [h]; simp [Function.update, hB]
    · simp [S₃', Function.update, h]
  rw [hS₃'clr, hS₃'B] at hpush
  have hR_out := M_R.outputsFun (x, S rowK)
  have hR_bit : BitstringEncoding.bitEncode (R (x, S rowK)) = [R (x, S rowK)] := rfl
  rw [hR_bit, List.map_singleton] at hR_out
  have hrunR := run_liftBlockR (Γ₁ := MyΓ) (σ₁ := MyReg) M_R.tm
    { r with flag := false, bit1 := b1d } S _ _ _ hR_out
  have hpopR := run_bPopFromOracleOut M_R { r with flag := false, bit1 := b1d }
    M_R.tm.initialState S (R (x, S rowK))
  have htot := hprep.seq (hpush.seq (hrunR.seq hpopR))
  refine ⟨b1d, htot.mono ?_⟩
  rw [hS₁A, hS₂X, BitstringEncoding.length_delimit, length_bitEncode_listBool,
    length_bitEncode_pair_listBool]
  omega

/-- One iteration of the main row loop: pop `sK`, read row `r_i`, compute `flip(r_i)`,
evaluate `R` twice, pop `v_i`, compute `b_i`, emit chosen row to `sOutR` and `b_i` to `sOutB`. -/
def bRowStep : CBlock M_R :=
  (liftBlockL M_R.tm <|
    (Block.single (.pop sK (fun r _ => r) .halt)).seq <|
    (bCopy sM sCnt sT1 sT2).seq <|
    (bMoveN sCnt sW sT1).seq <|
    (bRevMove sT1 sCurR).seq bXorRow).seq <|
  (bEvalR M_R sCurR).seq <|
  (liftBlockL M_R.tm (Block.single (.load (fun r => { r with r1Bit := r.flag }) .halt))).seq <|
  (bEvalR M_R sCurF).seq <|
  (liftBlockL M_R.tm <|
    (Block.single (.load (fun r => { r with r2Bit := r.flag })
      (.pop sV (fun r o => { r with bit1 := o.getD false })
        (.load (fun r => { r with
          bit2 := decide (r.bit1 = if r.r1Bit = r.r2Bit then r.tBit else decide (r.r2Bit = r.sBit)) })
          (.push sOutB (·.bit2) .halt))))).seq <|
    Block.ite (·.bit2)
      ((bRevMove sCurF sOutR).seq (bClear sCurR))
      ((bRevMove sCurR sOutR).seq (bClear sCurF)))

/-- Main loop over `sK` running `bRowStep`. -/
def bMainLoop : CBlock M_R :=
  Block.whilePeek (Sum.inl sK)
    (fun s o => ({ s.1 with flag := o.isSome }, s.2)) (fun s => s.1.flag)
    (bRowStep M_R)

lemma run_bRowStep (r : MyReg) (S : MyStk) (x : List Bool) (cs : List Bool) (c0 : Bool)
    (hK : S sK = c0 :: cs)
    (hEncX : S sEncX = BitstringEncoding.delimit (BitstringEncoding.bitEncode x))
    (hZlen : (S sZ).length = (S sM).length)
    (hCurR : S sCurR = []) (hCurF : S sCurF = []) (hCnt : S sCnt = [])
    (hA : S sA = []) (hB : S sB = []) (hT1 : S sT1 = []) (hT2 : S sT2 = []) :
    let m := (S sM).length
    let r_cur := takePad m (S sW)
    let f_cur := xorPad r_cur (S sZ)
    let r1 := R (x, r_cur)
    let r2 := R (x, f_cur)
    let vi := (S sV).headD false
    let bi := decide (vi = if r1 = r2 then r.tBit else decide (r2 = r.sBit))
    let chosen := if bi then f_cur else r_cur
    ∃ r' : MyReg,
      r'.sBit = r.sBit ∧ r'.tBit = r.tBit ∧
      BlockRun (bRowStep M_R) (r, M_R.tm.initialState) (combineStk S (emptyRStk M_R.tm))
        (r', M_R.tm.initialState)
        (combineStk
          (Function.update (Function.update (Function.update (Function.update (Function.update S
            sK cs) sW ((S sW).drop m)) sV (S sV).tail) sOutR (chosen.reverse ++ S sOutR))
            sOutB (bi :: S sOutB))
          (emptyRStk M_R.tm))
        (80 * m + 120 * x.length + 90 + 2 * M_R.time.eval (6 * x.length + 1 + 3 * m)) := by
  intro m r_cur f_cur r1 r2 vi bi chosen
  -- Part 1: pop sK, read r_cur, compute f_cur
  let S1 := Function.update S sK cs
  have hp1 : BlockRun (Block.single (.pop sK (fun r _ => r) .halt)) r S r S1 1 := by
    apply Block.run_single; simp [TM2.stepAux, hK, S1]
  have hS1T1 : S1 sT1 = [] := by simp [S1, Function.update, Fin.ext_iff, hT1]
  have hS1T2 : S1 sT2 = [] := by simp [S1, Function.update, Fin.ext_iff, hT2]
  obtain ⟨b1a, hp2⟩ := run_bCopy (src := sM) (dst := sCnt) (t1 := sT1) (t2 := sT2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) r S1 hS1T1 hS1T2
  let S2 := Function.update S1 sCnt (S1 sM ++ S1 sCnt)
  obtain ⟨b1b, hp3⟩ := run_bMoveN (cnt := sCnt) (src := sW) (dst := sT1)
    (by decide) (by decide) (by decide) { r with flag := false, bit1 := b1a } S2
  let S3 := Function.update (Function.update (Function.update S2 sCnt []) sW ((S2 sW).drop (S2 sCnt).length))
    sT1 ((takePad (S2 sCnt).length (S2 sW)).reverse ++ S2 sT1)
  obtain ⟨b1c, hp4⟩ := run_bRevMove (src := sT1) (dst := sCurR) (by decide)
    { r with flag := false, bit1 := b1b } S3
  let S4 := Function.update (Function.update S3 sT1 []) sCurR ((S3 sT1).reverse ++ S3 sCurR)
  have hS1M : S1 sM = S sM := by simp [S1, Function.update, Fin.ext_iff]
  have hS2Cnt : S2 sCnt = S sM := by simp [S2, S1, Function.update, Fin.ext_iff, hCnt]
  have hS2W : S2 sW = S sW := by simp [S2, S1, Function.update, Fin.ext_iff]
  have hS3T1 : S3 sT1 = r_cur.reverse := by
    have hS2T1 : S2 sT1 = [] := by simp [S2, Function.update, Fin.ext_iff, hS1T1]
    simp [S3, hS2Cnt, hS2W, hS2T1, r_cur, m]
  have hS4_eq : S4 = Function.update (Function.update (Function.update S sK cs) sW ((S sW).drop m))
      sCurR r_cur := by
    funext j
    fin_cases j <;> simp [S4, Function.update, Fin.ext_iff, hS3T1]
    all_goals simp [S3, S2, S1, Function.update, Fin.ext_iff, hS2Cnt, hS2W, hCurR, hCnt, hT1, m]
  change BlockRun _ _ S3 _ S4 _ at hp4
  rw [hS4_eq] at hp4
  let S4' := Function.update (Function.update (Function.update S sK cs) sW ((S sW).drop m)) sCurR r_cur
  have hS4'_e : S4' sCurF = [] ∧ S4' sA = [] ∧ S4' sB = [] ∧ S4' sT1 = [] ∧ S4' sT2 = [] := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [S4', Function.update, Fin.ext_iff, hCurF, hA, hB, hT1, hT2]
  obtain ⟨b1d, b2d, hp5⟩ := run_bXorRow { r with flag := false, bit1 := b1c } S4'
    hS4'_e.1 hS4'_e.2.1 hS4'_e.2.2.1 hS4'_e.2.2.2.1 hS4'_e.2.2.2.2
  have hS4'CurR : S4' sCurR = r_cur := by simp [S4']
  have hS4'Z : S4' sZ = S sZ := by simp [S4', Function.update, Fin.ext_iff]
  let S5 := Function.update S4' sCurF f_cur
  have hpart1_p : BlockRun
      ((Block.single (.pop sK (fun r _ => r) .halt)).seq <|
       (bCopy sM sCnt sT1 sT2).seq <|
       (bMoveN sCnt sW sT1).seq <|
       (bRevMove sT1 sCurR).seq bXorRow)
      r S { r with flag := false, bit1 := b1d, bit2 := b2d } S5 (28 * m + 20) := by
    have ht := hp1.seq (hp2.seq (hp3.seq (hp4.seq (by simpa [hS4'CurR, hS4'Z, f_cur] using hp5))))
    refine ht.mono ?_
    simp only [hS1M, hS2Cnt, hS3T1, hS4'CurR, hS4'Z, List.length_reverse, length_takePad, hZlen, r_cur, m]
    omega
  have hpart1 := run_liftBlockL M_R.tm _ _ _ _ _ M_R.tm.initialState (emptyRStk M_R.tm) _ hpart1_p
  -- Part 2: evaluate R on sCurR -> r1Bit
  have hS5_e : S5 sEncX = BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ∧
      S5 sA = [] ∧ S5 sB = [] ∧ S5 sT1 = [] ∧ S5 sT2 = [] ∧
      S5 sCurR = r_cur ∧ S5 sCurF = f_cur := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [S5, S4', Function.update, Fin.ext_iff, hEncX, hA, hB, hT1, hT2]
  obtain ⟨b1e, hev1⟩ := run_bEvalR M_R (rowK := sCurR) (by decide) (by decide) (by decide) (by decide) (by decide)
    { r with flag := false, bit1 := b1d, bit2 := b2d } S5 x
    hS5_e.1 hS5_e.2.1 hS5_e.2.2.1 hS5_e.2.2.2.1 hS5_e.2.2.2.2.1
  rw [hS5_e.2.2.2.2.2.1] at hev1
  have hsave1 := run_liftBlockL M_R.tm (Block.single (.load (fun r => { r with r1Bit := r.flag }) .halt))
    { r with flag := r1, bit1 := b1e, bit2 := b2d }
    { r with flag := r1, bit1 := b1e, bit2 := b2d, r1Bit := r1 } S5 S5
    M_R.tm.initialState (emptyRStk M_R.tm) 1 (Block.run_single _ _ S5 _ S5 rfl)
  -- Part 3: evaluate R on sCurF
  obtain ⟨b1f, hev2⟩ := run_bEvalR M_R (rowK := sCurF) (by decide) (by decide) (by decide) (by decide) (by decide)
    { r with flag := r1, bit1 := b1e, bit2 := b2d, r1Bit := r1 } S5 x
    hS5_e.1 hS5_e.2.1 hS5_e.2.2.1 hS5_e.2.2.2.1 hS5_e.2.2.2.2.1
  rw [hS5_e.2.2.2.2.2.2] at hev2
  -- Part 4: pop sV, compute bi, push bi to sOutB, move chosen to sOutR, clear other
  let r5 := { r with flag := r2, bit1 := b1f, bit2 := b2d, r1Bit := r1 }
  let r6 := { r5 with r2Bit := r2, bit1 := vi, bit2 := bi }
  let S6 := Function.update (Function.update S5 sV (S5 sV).tail) sOutB (bi :: S5 sOutB)
  have hS5V : S5 sV = S sV := by simp [S5, S4', Function.update, Fin.ext_iff]
  have hpopV : BlockRun
      (Block.single (.load (fun r => { r with r2Bit := r.flag })
        (.pop sV (fun r o => { r with bit1 := o.getD false })
          (.load (fun r => { r with
            bit2 := decide (r.bit1 = if r.r1Bit = r.r2Bit then r.tBit else decide (r.r2Bit = r.sBit)) })
            (.push sOutB (·.bit2) .halt)))))
      r5 S5 r6 S6 1 := by
    apply Block.run_single
    have hhv : (S5 sV).head?.getD false = vi := by rw [hS5V]; dsimp only [vi]; cases S sV <;> rfl
    simp [TM2.stepAux, hhv, r5, r6, S6, bi, r1, r2, Function.update_of_ne (by decide : sOutB ≠ sV)]
  have hS6CurF : S6 sCurF = f_cur := by simp [S6, Function.update, Fin.ext_iff, hS5_e.2.2.2.2.2.2]
  have hS6CurR : S6 sCurR = r_cur := by simp [S6, Function.update, Fin.ext_iff, hS5_e.2.2.2.2.2.1]
  have hbranch : ∃ b1g : Bool,
      BlockRun
        (Block.ite (·.bit2)
          ((bRevMove sCurF sOutR).seq (bClear sCurR))
          ((bRevMove sCurR sOutR).seq (bClear sCurF)))
        r6 S6 { r6 with flag := false, bit1 := b1g }
        (Function.update (Function.update (Function.update (Function.update (Function.update S
          sK cs) sW ((S sW).drop m)) sV (S sV).tail) sOutR (chosen.reverse ++ S sOutR))
          sOutB (bi :: S sOutB))
        (4 * m + 3) := by
    by_cases hbi : bi = true
    · obtain ⟨b1g, hm1⟩ := run_bRevMove (src := sCurF) (dst := sOutR) (by decide) r6 S6
      let S7 := Function.update (Function.update S6 sCurF []) sOutR ((S6 sCurF).reverse ++ S6 sOutR)
      have hm2 := run_bClear sCurR { r6 with flag := false, bit1 := b1g } S7
      have hS7CurR : S7 sCurR = r_cur := by simp [S7, Function.update, Fin.ext_iff, hS6CurR]
      have hfin : Function.update S7 sCurR [] =
          Function.update (Function.update (Function.update (Function.update (Function.update S
            sK cs) sW ((S sW).drop m)) sV (S sV).tail) sOutR (chosen.reverse ++ S sOutR))
            sOutB (bi :: S sOutB) := by
        funext j
        fin_cases j <;> simp [S7, S6, S5, S4', Function.update, Fin.ext_iff, hS6CurF, hS5V,
          hCurR, hCurF, chosen, hbi]
      rw [hfin] at hm2
      have hite := Block.run_ite_true (cond := (·.bit2))
        (B₂ := (bRevMove sCurR sOutR).seq (bClear sCurF)) (v := r6) (by simp [r6, hbi]) (hm1.seq hm2)
      refine ⟨b1g, hite.mono ?_⟩
      simp only [hS6CurF, hS7CurR, length_xorPad, length_takePad, f_cur, r_cur, m]
      omega
    · have hbi' : bi = false := Bool.eq_false_iff.mpr hbi
      obtain ⟨b1g, hm1⟩ := run_bRevMove (src := sCurR) (dst := sOutR) (by decide) r6 S6
      let S7 := Function.update (Function.update S6 sCurR []) sOutR ((S6 sCurR).reverse ++ S6 sOutR)
      have hm2 := run_bClear sCurF { r6 with flag := false, bit1 := b1g } S7
      have hS7CurF : S7 sCurF = f_cur := by simp [S7, Function.update, Fin.ext_iff, hS6CurF]
      have hfin : Function.update S7 sCurF [] =
          Function.update (Function.update (Function.update (Function.update (Function.update S
            sK cs) sW ((S sW).drop m)) sV (S sV).tail) sOutR (chosen.reverse ++ S sOutR))
            sOutB (bi :: S sOutB) := by
        funext j
        fin_cases j <;> simp [S7, S6, S5, S4', Function.update, Fin.ext_iff, hS6CurR, hS5V,
          hCurR, hCurF, chosen, hbi']
      rw [hfin] at hm2
      have hite := Block.run_ite_false (cond := (·.bit2))
        (B₁ := (bRevMove sCurF sOutR).seq (bClear sCurR)) (v := r6) (by simp [r6, hbi']) (hm1.seq hm2)
      refine ⟨b1g, hite.mono ?_⟩
      simp only [hS6CurR, hS7CurF, length_xorPad, length_takePad, f_cur, r_cur, m]
      omega
  obtain ⟨b1g, hbr⟩ := hbranch
  have hpart4 := run_liftBlockL M_R.tm _ _ _ _ _ M_R.tm.initialState (emptyRStk M_R.tm) _ (hpopV.seq hbr)
  have htot := hpart1.seq (hev1.seq (hsave1.seq (hev2.seq hpart4)))
  refine ⟨{ r6 with flag := false, bit1 := b1g }, rfl, rfl, htot.mono ?_⟩
  have hlr : r_cur.length = m := length_takePad m (S sW)
  have hlf : f_cur.length = m := by rw [length_xorPad, hlr]
  rw [hlr, hlf]
  omega

lemma run_bMainLoop (x : List Bool) :
    ∀ (ks : List Bool) (r : MyReg) (S : MyStk),
      S sK = ks →
      S sEncX = BitstringEncoding.delimit (BitstringEncoding.bitEncode x) →
      (S sZ).length = (S sM).length →
      S sCurR = [] → S sCurF = [] → S sCnt = [] →
      S sA = [] → S sB = [] → S sT1 = [] → S sT2 = [] →
      ∃ (r' : MyReg) (wF vF : List Bool),
        wF.length ≤ (S sW).length ∧ vF.length ≤ (S sV).length ∧
        let res := rowLoopSpec R (S sM).length x (S sZ) r.sBit r.tBit ks.length (S sW) (S sV)
        BlockRun (bMainLoop M_R) (r, M_R.tm.initialState) (combineStk S (emptyRStk M_R.tm))
          (r', M_R.tm.initialState)
          (combineStk
            (Function.update (Function.update (Function.update (Function.update (Function.update S
              sK []) sW wF) sV vF) sOutR (res.1.reverse ++ S sOutR))
              sOutB (res.2.reverse ++ S sOutB))
            (emptyRStk M_R.tm))
          (ks.length * (80 * (S sM).length + 120 * x.length + 91 +
            2 * M_R.time.eval (6 * x.length + 1 + 3 * (S sM).length)) + 1) := by
  intro ks
  induction ks with
  | nil =>
      intro r S hK _ _ _ _ _ _ _ _ _
      refine ⟨{ r with flag := false }, S sW, S sV, le_rfl, le_rfl, ?_⟩
      have hupd : Function.update (Function.update (Function.update (Function.update (Function.update S
          sK []) sW (S sW)) sV (S sV)) sOutR ([] ++ S sOutR)) sOutB ([] ++ S sOutB) = S := by
        funext j; fin_cases j <;> simp [Function.update, Fin.ext_iff, hK]
      simp only [List.length_nil, rowLoopSpec, List.reverse_nil, zero_mul, zero_add]
      rw [hupd]
      simpa [bMainLoop, combineStk, hK] using
        Block.run_whilePeek_false (k := (Sum.inl sK : MyK ⊕ M_R.tm.K))
          (setFlag := fun s o => ({ s.1 with flag := o.isSome }, s.2)) (getFlag := fun s => s.1.flag)
          (body := bRowStep M_R) (r, M_R.tm.initialState) (combineStk S (emptyRStk M_R.tm))
          (by simp [combineStk, hK])
  | cons c0 cs ih =>
      intro r S hK hEncX hZlen hCurR hCurF hCnt hA hB hT1 hT2
      let m := (S sM).length
      let r_cur := takePad m (S sW)
      let f_cur := xorPad r_cur (S sZ)
      let r1 := R (x, r_cur)
      let r2 := R (x, f_cur)
      let vi := (S sV).headD false
      let bi := decide (vi = if r1 = r2 then r.tBit else decide (r2 = r.sBit))
      let chosen := if bi then f_cur else r_cur
      obtain ⟨r1', hs1, ht1, hbody⟩ := run_bRowStep M_R { r with flag := true } S x cs c0
        hK hEncX hZlen hCurR hCurF hCnt hA hB hT1 hT2
      let S₁ := Function.update (Function.update (Function.update (Function.update (Function.update S
        sK cs) sW ((S sW).drop m)) sV (S sV).tail) sOutR (chosen.reverse ++ S sOutR))
        sOutB (bi :: S sOutB)
      have hS₁_inv : S₁ sK = cs ∧
          S₁ sEncX = BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ∧
          (S₁ sZ).length = (S₁ sM).length ∧
          S₁ sCurR = [] ∧ S₁ sCurF = [] ∧ S₁ sCnt = [] ∧
          S₁ sA = [] ∧ S₁ sB = [] ∧ S₁ sT1 = [] ∧ S₁ sT2 = [] ∧
          S₁ sM = S sM ∧ S₁ sZ = S sZ ∧ S₁ sW = (S sW).drop m ∧ S₁ sV = (S sV).tail ∧
          S₁ sOutR = chosen.reverse ++ S sOutR ∧ S₁ sOutB = bi :: S sOutB := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [S₁, Function.update, Fin.ext_iff, hEncX, hZlen, hCurR, hCurF, hCnt, hA, hB, hT1, hT2]
      obtain ⟨r', wF, vF, hwF, hvF, hrest⟩ := ih r1' S₁
        hS₁_inv.1 hS₁_inv.2.1 hS₁_inv.2.2.1 hS₁_inv.2.2.2.1 hS₁_inv.2.2.2.2.1
        hS₁_inv.2.2.2.2.2.1 hS₁_inv.2.2.2.2.2.2.1 hS₁_inv.2.2.2.2.2.2.2.1
        hS₁_inv.2.2.2.2.2.2.2.2.1 hS₁_inv.2.2.2.2.2.2.2.2.2.1
      have hS₁M : S₁ sM = S sM := hS₁_inv.2.2.2.2.2.2.2.2.2.2.1
      have hS₁Z : S₁ sZ = S sZ := hS₁_inv.2.2.2.2.2.2.2.2.2.2.2.1
      have hS₁W : S₁ sW = (S sW).drop m := hS₁_inv.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hS₁V : S₁ sV = (S sV).tail := hS₁_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hS₁OutR : S₁ sOutR = chosen.reverse ++ S sOutR := hS₁_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hS₁OutB : S₁ sOutB = bi :: S sOutB := hS₁_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      dsimp only [bMainLoop] at hrest
      have hupd : Function.update (Function.update (Function.update (Function.update (Function.update S₁
          sK []) sW wF) sV vF)
          sOutR ((rowLoopSpec R (S₁ sM).length x (S₁ sZ) r1'.sBit r1'.tBit cs.length (S₁ sW) (S₁ sV)).1.reverse ++ S₁ sOutR))
          sOutB ((rowLoopSpec R (S₁ sM).length x (S₁ sZ) r1'.sBit r1'.tBit cs.length (S₁ sW) (S₁ sV)).2.reverse ++ S₁ sOutB) =
          Function.update (Function.update (Function.update (Function.update (Function.update S
            sK []) sW wF) sV vF)
            sOutR ((rowLoopSpec R m x (S sZ) r.sBit r.tBit (c0 :: cs).length (S sW) (S sV)).1.reverse ++ S sOutR))
            sOutB ((rowLoopSpec R m x (S sZ) r.sBit r.tBit (c0 :: cs).length (S sW) (S sV)).2.reverse ++ S sOutB) := by
        funext j
        fin_cases j <;> simp [S₁, Function.update, Fin.ext_iff, hS₁M, hS₁Z, hS₁W, hS₁V,
          hS₁OutR, hS₁OutB, hs1, ht1, rowLoopSpec, r_cur, f_cur, r1, r2, vi, bi, chosen, m,
          List.reverse_append, List.reverse_cons]
      rw [hupd] at hrest
      have hbody' : BlockRun (bRowStep M_R)
          (({ r with flag := ((combineStk S (emptyRStk M_R.tm) (Sum.inl sK)).head?).isSome }, M_R.tm.initialState))
          (combineStk S (emptyRStk M_R.tm)) (r1', M_R.tm.initialState)
          (combineStk S₁ (emptyRStk M_R.tm))
          (80 * (S sM).length + 120 * x.length + 90 +
            2 * M_R.time.eval (6 * x.length + 1 + 3 * (S sM).length)) := by
        have hfl : (combineStk S (emptyRStk M_R.tm) (Sum.inl sK)).head?.isSome = true := by
          simp [combineStk, hK]
        rw [hfl]
        exact hbody
      have hstep := Block.run_whilePeek_step (k := (Sum.inl sK : MyK ⊕ M_R.tm.K))
        (setFlag := fun s o => ({ s.1 with flag := o.isSome }, s.2)) (getFlag := fun s => s.1.flag)
        (body := bRowStep M_R) (v := (r, M_R.tm.initialState)) (S := combineStk S (emptyRStk M_R.tm))
        (by simp [combineStk, hK]) hbody' hrest
      refine ⟨r', wF, vF, hwF.trans (by rw [hS₁W]; simp), hvF.trans (by rw [hS₁V]; simp), ?_⟩
      refine hstep.mono ?_
      rw [hS₁M]
      simp only [List.length_cons]
      ring_nf
      omega

/-- The complete polytime decoder machine block `bFull p M_R`. -/
def bFull (p : Polynomial ℕ) : CBlock M_R :=
  (liftBlockL M_R.tm (bPrep p)).seq ((bMainLoop M_R).seq (liftBlockL M_R.tm bFinish))

/-- Convert `bFull p M_R` into a `FinTM2` with input stack `inl sIn` and output stack `inl sOut`. -/
def tmFull (p : Polynomial ℕ) : FinTM2 where
  K := MyK ⊕ M_R.tm.K
  kDecidableEq := @instDecidableEqSum MyK M_R.tm.K inferInstance M_R.tm.kDecidableEq
  kFin := @instFintypeSum MyK M_R.tm.K inferInstance M_R.tm.kFin
  k₀ := Sum.inl sIn
  k₁ := Sum.inl sOut
  Γ := Sum.elim MyΓ M_R.tm.Γ
  Λ := (bFull M_R p).Λ
  main := (bFull M_R p).entry
  ΛFin := (bFull M_R p).ΛFin
  σ := MyReg × M_R.tm.σ
  initialState := (default, M_R.tm.initialState)
  σFin := @instFintypeProd MyReg M_R.tm.σ inferInstance M_R.tm.σFin
  Γk₀Fin := (inferInstance : Fintype Bool)
  m := (bFull M_R p).m

lemma poly_eval_mono (q : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : q.eval a ≤ q.eval b := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
      simp only [Polynomial.eval_add]
      exact Nat.add_le_add ih₁ ih₂
  | monomial n c =>
      simp only [Polynomial.eval_monomial]
      exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

/-- Explicit polynomial time bound for `tmFull M_R p`. -/
noncomputable def polyTotal (p : Polynomial ℕ) : Polynomial ℕ :=
  let coeffs := (List.range (p.natDegree + 1)).map p.coeff
  let L_poly := Polynomial.C 2 * (Polynomial.X + p + Polynomial.C 2)
  let K_poly := Polynomial.C 60 * L_poly
  let R_arg := Polynomial.C 6 * Polynomial.X + Polynomial.C 1 + Polynomial.C 3 * p
  let R_time := M_R.time.comp R_arg
  Polynomial.C 65 * Polynomial.X + polyEvalHorner coeffs +
    Polynomial.C 40 * p + Polynomial.C 1900 * L_poly +
    K_poly * (Polynomial.C 48 * (Polynomial.C 59 * L_poly + Polynomial.C 1 + Polynomial.C 4 * K_poly) + Polynomial.C 250) +
    K_poly * (Polynomial.C 85 * p + Polynomial.C 140 * Polynomial.X + Polynomial.C 100 + Polynomial.C 2 * R_time) +
    Polynomial.C 10 * K_poly * p + Polynomial.C 30 * K_poly + Polynomial.C 1000

end OracleSubroutine

lemma isPolyTime_F_spec {R : List Bool × List Bool → Bool}
    (M_R : TM2ComputableInPolyTime
      (BitstringEncoding.bitEncode : List Bool × List Bool → List Bool)
      (BitstringEncoding.bitEncode : Bool → List Bool) R)
    (p : Polynomial ℕ) :
    ComplexityTheory.IsPolyTime (F_spec p R) := by
  refine ⟨{
    tm := tmFull M_R p
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := polyTotal M_R p
    outputsFun := fun inp => by
      have hprop : ∃ steps ≤ (polyTotal M_R p).eval (BitstringEncoding.bitEncode inp).length,
          (flip bind (tmFull M_R p).step)^[steps]
            (some (initList (tmFull M_R p) (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode inp)))) =
            Option.map (haltList (tmFull M_R p))
              (some (List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode (F_spec p R inp)))) := by
        rcases inp with ⟨xs, w⟩
        set n := xs.length
        set m := p.eval n
        set l := 2 * (n + m + 2)
        set k := 60 * l
        set L := (BitstringEncoding.bitEncode (xs, w)).length
        have hL_eq : L = 6 * n + 1 + 3 * w.length := length_bitEncode_pair_listBool xs w
        have hn_le : n ≤ L := by omega
        have hw_le : w.length ≤ L := by omega
        -- Phase 1–4: bPrep
        obtain ⟨rP, uM, uL, uK, numF, denF, hrPs, hrPt, huM, huL, huK, hnl, hdl, hprep_p⟩ :=
          run_bPrep p xs w
        set s := w.headD false
        set t := w.tail.headD false
        set w1 := w.drop 2
        set x := takePad n w1
        set w2 := w1.drop n
        set z := takePad m w2
        set w3 := w2.drop m
        set cBits := takePad (59 * l) w3
        set w4 := w3.drop (59 * l)
        set vBits := arithDecBitLoop k cBits (List.replicate (59 * l) false ++ [true])
        let S_prep := Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update (Function.update
            (fun _ => []) sW w4) sN (List.replicate n false)) sM uM) sL uL) sK uK)
            sEncX (BitstringEncoding.delimit (BitstringEncoding.bitEncode x)))
            sZ z) sNum numF) sDen denF) sV vBits
        have hprep := run_liftBlockL M_R.tm (bPrep p) _ _ _ _ M_R.tm.initialState (emptyRStk M_R.tm) _ hprep_p
        -- Phase 5: bMainLoop
        have hSp_inv : S_prep sK = uK ∧
            S_prep sEncX = BitstringEncoding.delimit (BitstringEncoding.bitEncode x) ∧
            (S_prep sZ).length = (S_prep sM).length ∧
            S_prep sCurR = [] ∧ S_prep sCurF = [] ∧ S_prep sCnt = [] ∧
            S_prep sA = [] ∧ S_prep sB = [] ∧ S_prep sT1 = [] ∧ S_prep sT2 = [] ∧
            S_prep sM = uM ∧ S_prep sZ = z ∧ S_prep sW = w4 ∧ S_prep sV = vBits ∧
            S_prep sOutR = [] ∧ S_prep sOutB = [] := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [S_prep, Function.update, Fin.ext_iff, huM, z, length_takePad, m, n]
        obtain ⟨rM, wF, vF, hwF, hvF, hmain⟩ := run_bMainLoop M_R x uK rP S_prep
          hSp_inv.1 hSp_inv.2.1 hSp_inv.2.2.1 hSp_inv.2.2.2.1 hSp_inv.2.2.2.2.1
          hSp_inv.2.2.2.2.2.1 hSp_inv.2.2.2.2.2.2.1 hSp_inv.2.2.2.2.2.2.2.1
          hSp_inv.2.2.2.2.2.2.2.2.1 hSp_inv.2.2.2.2.2.2.2.2.2.1
        set res := rowLoopSpec R m x z s t k w4 vBits
        have hres_eq : rowLoopSpec R (S_prep sM).length x (S_prep sZ) rP.sBit rP.tBit uK.length
            (S_prep sW) (S_prep sV) = res := by
          rw [hSp_inv.2.2.2.2.2.2.2.2.2.2.1, huM, hSp_inv.2.2.2.2.2.2.2.2.2.2.2.1, hrPs, hrPt, huK,
            hSp_inv.2.2.2.2.2.2.2.2.2.2.2.2.1, hSp_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        let S_mid := Function.update (Function.update (Function.update (Function.update (Function.update S_prep
          sK []) sW wF) sV vF) sOutR (res.1.reverse ++ S_prep sOutR))
          sOutB (res.2.reverse ++ S_prep sOutB)
        rw [hres_eq] at hmain
        -- Phase 6: bFinish
        have hSm_e : S_mid sIn = [] ∧ S_mid sOut = [] ∧ S_mid sK = [] ∧
            S_mid sCurR = [] ∧ S_mid sCurF = [] ∧ S_mid sCnt = [] ∧ S_mid sCnt2 = [] ∧
            S_mid sA = [] ∧ S_mid sB = [] ∧ S_mid sC = [] ∧
            S_mid sT1 = [] ∧ S_mid sT2 = [] ∧ S_mid sT3 = [] := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp [S_mid, S_prep, Function.update, Fin.ext_iff]
        have hfin_p := run_bFinish rM S_mid
          hSm_e.1 hSm_e.2.1 hSm_e.2.2.1 hSm_e.2.2.2.1 hSm_e.2.2.2.2.1
          hSm_e.2.2.2.2.2.1 hSm_e.2.2.2.2.2.2.1 hSm_e.2.2.2.2.2.2.2.1
          hSm_e.2.2.2.2.2.2.2.2.1 hSm_e.2.2.2.2.2.2.2.2.2.1 hSm_e.2.2.2.2.2.2.2.2.2.2.1
          hSm_e.2.2.2.2.2.2.2.2.2.2.2.1 hSm_e.2.2.2.2.2.2.2.2.2.2.2.2
        have hSmOutR : S_mid sOutR = res.1.reverse := by
          simp [S_mid, Function.update, Fin.ext_iff, hSp_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
        have hSmOutB : S_mid sOutB = res.2.reverse := by
          simp [S_mid, Function.update, Fin.ext_iff, hSp_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
        have hfin := run_liftBlockL M_R.tm bFinish _ _ _ _ M_R.tm.initialState (emptyRStk M_R.tm) _ hfin_p
        have htot := hprep.seq (hmain.seq hfin)
        -- Show start/end configurations match initList/haltList of tmFull
        have hinit_eq : combineStk (initMyStk (BitstringEncoding.bitEncode (xs, w))) (emptyRStk M_R.tm) =
            (initList (tmFull M_R p) (BitstringEncoding.bitEncode (xs, w))).stk := by
          funext j; cases j with
          | inl a =>
              by_cases h : a = sIn
              · subst h; rfl
              · simp [combineStk, initMyStk, initList, tmFull, Function.update, h]
          | inr b => simp [combineStk, emptyRStk, initList, tmFull]
        have hhalt_eq : combineStk (haltMyStk (BitstringEncoding.bitEncode (F_spec p R (xs, w)))) (emptyRStk M_R.tm) =
            (haltList (tmFull M_R p) (BitstringEncoding.bitEncode (F_spec p R (xs, w)))).stk := by
          funext j; cases j with
          | inl a =>
              by_cases h : a = sOut
              · subst h; rfl
              · simp [combineStk, haltMyStk, haltList, tmFull, Function.update, h]
          | inr b => simp [combineStk, emptyRStk, haltList, tmFull]
        have hout_eq : (S_mid sOutR).reverse ++ (S_mid sOutB).reverse = F_spec p R (xs, w) := by
          rw [hSmOutR, hSmOutB, List.reverse_reverse, List.reverse_reverse]
          rfl
        -- Bound total time by (polyTotal M_R p).eval L
        have htime :
            4 * w.length + (polyEvalHorner ((List.range (p.natDegree + 1)).map p.coeff)).eval n +
              35 * n + 30 * m + 1550 * l + k * (48 * (59 * l + 1 + 4 * k) + 235) + 700 +
            ((uK.length * (80 * (S_prep sM).length + 120 * x.length + 91 +
              2 * M_R.time.eval (6 * x.length + 1 + 3 * (S_prep sM).length)) + 1) +
             (6 * (S_mid sOutR).length + 6 * (S_mid sOutB).length +
              2 * ((S_mid sW).length + (S_mid sN).length + (S_mid sM).length + (S_mid sL).length +
                (S_mid sEncX).length + (S_mid sZ).length + (S_mid sNum).length +
                (S_mid sDen).length + (S_mid sV).length) + 20)) ≤
            (polyTotal M_R p).eval L := by
          have hlenRes := length_rowLoopSpec R m x z s t k w4 vBits
          have hlenV : vBits.length = k := by
            have hvlen : ∀ j a b, (arithDecBitLoop j a b).length = j := by
              intro j; induction j with | zero => intros; rfl | succ j ih => intros; simp [arithDecBitLoop, ih]
            exact hvlen k _ _
          have hSm_lens :
              (S_mid sW).length ≤ w.length ∧ (S_mid sN).length = n ∧ (S_mid sM).length = m ∧
              (S_mid sL).length = l ∧ (S_mid sEncX).length = 6 * n + 1 ∧ (S_mid sZ).length = m ∧
              (S_mid sNum).length ≤ 59 * l + 1 + 4 * k ∧ (S_mid sDen).length ≤ 59 * l + 1 + 4 * k ∧
              (S_mid sV).length ≤ k := by
            have hw4_le : w4.length ≤ w.length := by simp [w4, w3, w2, w1]
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · have : S_mid sW = wF := by simp [S_mid, Function.update, Fin.ext_iff]
              rw [this]; exact hwF.trans (by rw [hSp_inv.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hw4_le)
            · have : S_mid sN = List.replicate n false := by simp [S_mid, S_prep, Function.update, Fin.ext_iff]
              rw [this]; simp
            · have : S_mid sM = uM := by simp [S_mid, S_prep, Function.update, Fin.ext_iff]
              rw [this]; exact huM
            · have : S_mid sL = uL := by simp [S_mid, S_prep, Function.update, Fin.ext_iff]
              rw [this]; exact huL
            · have : S_mid sEncX = BitstringEncoding.delimit (BitstringEncoding.bitEncode x) := by
                simp [S_mid, S_prep, Function.update, Fin.ext_iff]
              rw [this, BitstringEncoding.length_delimit, length_bitEncode_listBool, length_takePad]
              omega
            · have : S_mid sZ = z := by simp [S_mid, S_prep, Function.update, Fin.ext_iff]
              rw [this, length_takePad]
            · have : S_mid sNum = numF := by simp [S_mid, S_prep, Function.update, Fin.ext_iff]
              rw [this]; exact hnl
            · have : S_mid sDen = denF := by simp [S_mid, S_prep, Function.update, Fin.ext_iff]
              rw [this]; exact hdl
            · have : S_mid sV = vF := by simp [S_mid, Function.update, Fin.ext_iff]
              rw [this]; exact hvF.trans (by rw [hSp_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hlenV])
          have hxlen : x.length = n := length_takePad n w1
          have hm_le : m ≤ p.eval L := poly_eval_mono p hn_le
          have hph_le : (polyEvalHorner ((List.range (p.natDegree + 1)).map p.coeff)).eval n ≤
              (polyEvalHorner ((List.range (p.natDegree + 1)).map p.coeff)).eval L :=
            poly_eval_mono _ hn_le
          set Lp := (Polynomial.C 2 * (Polynomial.X + p + Polynomial.C 2)).eval L
          set Kp := (Polynomial.C 60 * (Polynomial.C 2 * (Polynomial.X + p + Polynomial.C 2))).eval L
          have hl_le : l ≤ Lp := by
            simp only [Lp, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
            omega
          have hk_le : k ≤ Kp := by
            have hKp : Kp = 60 * Lp := by
              simp only [Kp, Lp, Polynomial.eval_mul, Polynomial.eval_C]
            rw [hKp]
            exact Nat.mul_le_mul_left 60 hl_le
          have hR_le : M_R.time.eval (6 * n + 1 + 3 * m) ≤
              (M_R.time.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 1 + Polynomial.C 3 * p)).eval L := by
            rw [Polynomial.eval_comp]
            apply poly_eval_mono
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            omega
          rw [huK, hSp_inv.2.2.2.2.2.2.2.2.2.2.1, huM, hxlen, hSmOutR, hSmOutB,
            List.length_reverse, List.length_reverse, hlenRes.1, hlenRes.2]
          have hkm_le : k * m ≤ Kp * p.eval L := Nat.mul_le_mul hk_le hm_le
          have hk_term1 : k * (48 * (59 * l + 1 + 4 * k) + 235) ≤
              Kp * (48 * (59 * Lp + 1 + 4 * Kp) + 250) := by
            apply Nat.mul_le_mul hk_le
            omega
          have hk_term2 : k * (80 * m + 120 * n + 91 + 2 * M_R.time.eval (6 * n + 1 + 3 * m)) ≤
              Kp * (85 * p.eval L + 140 * L + 100 +
                2 * (M_R.time.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 1 + Polynomial.C 3 * p)).eval L) := by
            apply Nat.mul_le_mul hk_le
            omega
          have hpoly : (polyTotal M_R p).eval L =
              65 * L + (polyEvalHorner ((List.range (p.natDegree + 1)).map p.coeff)).eval L +
                40 * p.eval L + 1900 * Lp +
                Kp * (48 * (59 * Lp + 1 + 4 * Kp) + 250) +
                Kp * (85 * p.eval L + 140 * L + 100 +
                  2 * (M_R.time.comp (Polynomial.C 6 * Polynomial.X + Polynomial.C 1 + Polynomial.C 3 * p)).eval L) +
                10 * Kp * p.eval L + 30 * Kp + 1000 := by
            simp only [polyTotal, Lp, Kp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
          rw [hpoly]
          have h10km : 10 * (k * m) ≤ 10 * Kp * p.eval L := by
            calc 10 * (k * m) ≤ 10 * (Kp * p.eval L) := Nat.mul_le_mul_left 10 hkm_le
              _ = 10 * Kp * p.eval L := by ring
          have hlin : ∀ (nw nn nm nl nk nL npL nLp nKp phn phL t1l t1L t2l t2L km km10
              sw sn sm sl senc sz snum sden sv : ℕ),
              nw ≤ nL → nn ≤ nL → nm ≤ npL → nl ≤ nLp → nk ≤ nKp →
              phn ≤ phL → t1l ≤ t1L → t2l ≤ t2L → 10 * km ≤ km10 →
              sw ≤ nw → sn = nn → sm = nm → sl = nl → senc = 6 * nn + 1 → sz = nm →
              snum ≤ 59 * nl + 1 + 4 * nk → sden ≤ 59 * nl + 1 + 4 * nk → sv ≤ nk →
              4 * nw + phn + 35 * nn + 30 * nm + 1550 * nl + t1l + 700 +
                ((t2l + 1) + (6 * km + 6 * nk +
                  2 * (sw + sn + sm + sl + senc + sz + snum + sden + sv) + 20)) ≤
              65 * nL + phL + 40 * npL + 1900 * nLp + t1L + t2L + km10 + 30 * nKp + 1000 := by
            intro nw nn nm nl nk nL npL nLp nKp phn phL t1l t1L t2l t2L km km10
              sw sn sm sl senc sz snum sden sv
              h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
            linarith
          exact hlin w.length n m l k L (p.eval L) Lp Kp _ _ _ _ _ _ (k * m) (10 * Kp * p.eval L)
            _ _ _ _ _ _ _ _ _
            hw_le hn_le hm_le hl_le hk_le hph_le hk_term1 hk_term2 h10km
            hSm_lens.1 hSm_lens.2.1 hSm_lens.2.2.1 hSm_lens.2.2.2.1 hSm_lens.2.2.2.2.1
            hSm_lens.2.2.2.2.2.1 hSm_lens.2.2.2.2.2.2.1 hSm_lens.2.2.2.2.2.2.2.1
            hSm_lens.2.2.2.2.2.2.2.2
        have hfinal_run := htot.mono htime
        rw [hinit_eq, hout_eq, hhalt_eq] at hfinal_run
        rcases hfinal_run with ⟨steps, hsteps_le, heval⟩
        refine ⟨steps, hsteps_le, ?_⟩
        have h1 : List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode (xs, w)) =
            BitstringEncoding.bitEncode (xs, w) := List.map_id _
        have h2 : List.map (Equiv.refl Bool).invFun (BitstringEncoding.bitEncode (F_spec p R (xs, w))) =
            BitstringEncoding.bitEncode (F_spec p R (xs, w)) := List.map_id _
        have hheval : (flip bind (tmFull M_R p).step)^[steps]
            (some (initList (tmFull M_R p) (BitstringEncoding.bitEncode (xs, w)))) =
          some (haltList (tmFull M_R p) (BitstringEncoding.bitEncode (F_spec p R (xs, w)))) := heval
        exact (congrArg (fun u : List Bool =>
            (flip bind (tmFull M_R p).step)^[steps] (some (initList (tmFull M_R p) u))) h1).trans
          (hheval.trans (congrArg (fun u : List Bool =>
            Option.map (haltList (tmFull M_R p)) (some u)) h2.symm))
      exact ⟨⟨Classical.choose hprop, (Classical.choose_spec hprop).2⟩, (Classical.choose_spec hprop).1⟩
  }⟩

end FullMachine

/-- The complete proof of hypothesis `H2`! -/
theorem H2_proved :
    ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), ComplexityTheory.IsPolyTime R →
      ∃ F : List Bool × List Bool → List Bool, ComplexityTheory.IsPolyTime F ∧ ∀ n : ℕ,
        let m := p.eval n
        let l := 2 * (n + m + 2)
        let k := 60 * l
        let H := Finset.univ.filter (fun v : Fin k → Bool =>
          35 * l ≤ (Finset.univ.filter fun i => v i = true).card)
        H.card ≤ 2 ^ (59 * l) →
        ∀ (x : Fin n → Bool) (z : Fin m → Bool) (s t : Bool)
          (r : Fin k → Fin m → Bool) (v : Fin k → Bool), v ∈ H →
        let flip := fun a : Fin m → Bool => fun j => xor (a j) (z j)
        let P := fun a : Fin m → Bool => R (List.ofFn x, List.ofFn a)
        let b := fun i => decide (v i = (if P (r i) = P (flip (r i)) then t
          else decide (P (flip (r i)) = s)))
        ∃ w : List Bool, w.length = m * k + (n + m + 2) + 59 * l ∧
          F (List.replicate n false, w) =
            (List.ofFn fun i => List.ofFn (if b i then flip (r i) else r i)).flatten ++ List.ofFn b := by
  intro p R hR
  rcases hR with ⟨M_R⟩
  exact ⟨F_spec p R, isPolyTime_F_spec M_R p, fun n _ => F_spec_correct p R n⟩

end OMA_BPP_H2_Proof

theorem OMA.solution : OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R2.H2 :=
  OMA_BPP_H2_Proof.H2_proved
