import OMAStatements.S_tc0_vs_nc1

-- Reduction tc0-vs-nc1.R2 of Is TC0 strictly weaker than NC1?
-- Credit: @LogicSeeker77
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Allender–Koucký Self-Reduction for the 2-Generator S₅ Word Problem

We instantiate the candidate `NC1` family with the 2-generator word problem `W` over `S₅`
(`Equiv.Perm (Fin 5)`) using the canonical generating pair `g₀ = (0 1)` (`Equiv.swap 0 1`)
and `g₁ = (0 1 2 3 4)` (`Equiv.addRight 1`).

* `main` proves unconditionally (no `sorry`) that `W ∈ InNC1` via a balanced binary tree of
  `S₅`-indicator Boolean formulas of size `≤ 1536 * (n + 1) ^ 9`.
* `H1` states the Allender–Koucký (2010) self-reducibility / size-amplification property for `W`:
  if `W ∈ InTC0`, then for every integer `r ≥ 1`, `W` admits constant-depth threshold circuits
  satisfying `C.size ^ r ≤ c * (n + 1) ^ (r + 1)` (i.e. `O(n^(1 + 1/r))` size).
  Because `⟨g₀, g₁⟩ = S₅` and `gcd(ord g₀, ord g₁) = gcd(2, 5) = 1`, every permutation in `S₅`
  admits a word of a single fixed length `L` in `{g₀, g₁}`, enabling constant-height `b`-ary
  tree block compression of `W`.
* `H2` states the complementary Allender–Koucký fixed-exponent superlinear threshold-circuit
  lower bound for `W`: there exists `r ≥ 1` such that for every depth `d` and constant `c`,
  some input length `n` evades all valid depth-`d` threshold circuits with
  `C.size ^ r ≤ c * (n + 1) ^ (r + 1)`.
-/

namespace OMA.R_tc0_vs_nc1_R2

open OMA.S_tc0_vs_nc1

/-- Allender–Koucký size amplification for the 2-generator `S₅` word problem:
    membership in `TC0` yields constant-depth threshold circuits of size `O(n^(1 + 1/r))`
    for every `r ≥ 1`. -/
def H1 : Prop :=
  let step : Bool → Equiv.Perm (Fin 5) :=
    fun b => if b then Equiv.addRight (1 : Fin 5) else Equiv.swap 0 1
  let W : (n : ℕ) → (Fin n → Bool) → Bool :=
    fun _ x => decide ((List.ofFn x).foldl (fun p b => p * step b) 1 = 1)
  InTC0 W →
  ∀ r : ℕ, 1 ≤ r →
    ∃ d c : ℕ, ∀ n : ℕ,
      ∃ C : Circuit,
        C.Valid n ∧ C.depth n ≤ d ∧
        C.size ^ r ≤ c * (n + 1) ^ (r + 1) ∧
        ∀ x : Fin n → Bool, C.eval (List.ofFn x) = W n x

/-- Superlinear threshold-circuit lower bound for the 2-generator `S₅` word problem:
    for some fixed `r ≥ 1`, no constant depth `d` and constant `c` suffice to compute `W`
    within size `O(n^(1 + 1/r))` on all input lengths `n`. -/
def H2 : Prop :=
  let step : Bool → Equiv.Perm (Fin 5) :=
    fun b => if b then Equiv.addRight (1 : Fin 5) else Equiv.swap 0 1
  let W : (n : ℕ) → (Fin n → Bool) → Bool :=
    fun _ x => decide ((List.ofFn x).foldl (fun p b => p * step b) 1 = 1)
  ∃ r : ℕ, 1 ≤ r ∧
    ∀ d c : ℕ, ∃ n : ℕ,
      ∀ C : Circuit,
        C.Valid n → C.depth n ≤ d →
        C.size ^ r ≤ c * (n + 1) ^ (r + 1) →
        ∃ x : Fin n → Bool, C.eval (List.ofFn x) ≠ W n x

-- [LTS_MATHLIB_GEM] Balanced-tree NC1 formula construction for finite group word problems
section WordProblemInNC1

lemma foldl_mul_acc {G : Type*} [Monoid G] (step : Bool → G) (l : List Bool) :
    ∀ a : G, l.foldl (fun p b => p * step b) a = a * l.foldl (fun p b => p * step b) 1 := by
  induction l with
  | nil =>
    intro a
    simp
  | cons b tl ih =>
    intro a
    simp only [List.foldl_cons, one_mul]
    rw [ih (a * step b), ih (step b), mul_assoc]

lemma foldl_mul_append {G : Type*} [Monoid G] (step : Bool → G) (l₁ l₂ : List Bool) :
    (l₁ ++ l₂).foldl (fun p b => p * step b) 1 =
      l₁.foldl (fun p b => p * step b) 1 * l₂.foldl (fun p b => p * step b) 1 := by
  rw [List.foldl_append, foldl_mul_acc]

lemma list_take_add {α : Type*} (l : List α) :
    ∀ a b : ℕ, l.take (a + b) = l.take a ++ (l.drop a).take b := by
  induction l with
  | nil =>
    intro a b
    simp
  | cons hd tl ih =>
    intro a b
    cases a with
    | zero => simp
    | succ a =>
      rw [Nat.succ_add]
      simp [ih a b]

lemma ofFn_drop_take_one {n : ℕ} (x : Fin n → Bool) (start : ℕ) (hlt : start < n) :
    ((List.ofFn x).drop start).take 1 = [x ⟨start, hlt⟩] := by
  have hlen : start < (List.ofFn x).length := by simpa using hlt
  have hdrop : (List.ofFn x).drop start = (List.ofFn x)[start] :: (List.ofFn x).drop (start + 1) :=
    List.drop_eq_getElem_cons hlen
  rw [hdrop]
  simp

lemma orList_formula {V : Type} (M : ℕ) (fs : List (Formula V))
    (hsz : ∀ F ∈ fs, F.size ≤ M) :
    ∃ F : Formula V,
      F.size ≤ fs.length * (M + 1) + 1 ∧
      ∀ x : V → Bool, F.eval x = fs.any (fun G => G.eval x) := by
  induction fs with
  | nil =>
    refine ⟨Formula.const false, by simp [Formula.size], fun _ => rfl⟩
  | cons F₀ tl ih =>
    have hF₀ : F₀.size ≤ M := hsz F₀ (by simp)
    obtain ⟨Ftl, hFtl_sz, hFtl_ev⟩ := ih (fun F hF => hsz F (by simp [hF]))
    refine ⟨Formula.or F₀ Ftl, ?_, ?_⟩
    · simp only [Formula.size, List.length_cons]
      have : (tl.length + 1) * (M + 1) + 1 = tl.length * (M + 1) + M + 2 := by ring
      omega
    · intro x
      simp [Formula.eval, hFtl_ev]

lemma indicator_tree {n : ℕ} (step : Bool → Equiv.Perm (Fin 5)) :
    ∀ (h : ℕ) (start len : ℕ), len ≤ 2 ^ h →
      ∀ g : Equiv.Perm (Fin 5),
        ∃ F : Formula (Fin n),
          F.size ≤ 3 * 512 ^ h ∧
          ∀ x : Fin n → Bool,
            F.eval x =
              decide ((((List.ofFn x).drop start).take len).foldl
                (fun p b => p * step b) 1 = g) := by
  intro h
  induction h with
  | zero =>
    intro start len hlen g
    have hlen1 : len = 0 ∨ len = 1 := by omega
    rcases hlen1 with rfl | rfl
    · refine ⟨Formula.const (decide ((1 : Equiv.Perm (Fin 5)) = g)), ?_, ?_⟩
      · simp [Formula.size]
      · intro x
        apply Bool.eq_iff_iff.mpr
        simp only [Formula.eval, List.take_zero, List.foldl_nil]
        exact ⟨fun h => decide_eq_true (of_decide_eq_true h),
               fun h => decide_eq_true (of_decide_eq_true h)⟩
    · by_cases hlt : start < n
      · cases h0 : decide (step false = g) <;> cases h1 : decide (step true = g)
        · refine ⟨Formula.const false, by simp [Formula.size], fun x => ?_⟩
          rw [ofFn_drop_take_one x start hlt]
          simp only [Formula.eval, List.foldl_cons, List.foldl_nil, one_mul]
          cases x ⟨start, hlt⟩ <;> simp [h0, h1]
        · refine ⟨Formula.var ⟨start, hlt⟩, by simp [Formula.size], fun x => ?_⟩
          rw [ofFn_drop_take_one x start hlt]
          simp only [Formula.eval, List.foldl_cons, List.foldl_nil, one_mul]
          cases x ⟨start, hlt⟩ <;> simp [h0, h1]
        · refine ⟨Formula.not (Formula.var ⟨start, hlt⟩), by simp [Formula.size], fun x => ?_⟩
          rw [ofFn_drop_take_one x start hlt]
          simp only [Formula.eval, List.foldl_cons, List.foldl_nil, one_mul]
          cases x ⟨start, hlt⟩ <;> simp [h0, h1]
        · refine ⟨Formula.const true, by simp [Formula.size], fun x => ?_⟩
          rw [ofFn_drop_take_one x start hlt]
          simp only [Formula.eval, List.foldl_cons, List.foldl_nil, one_mul]
          cases x ⟨start, hlt⟩ <;> simp [h0, h1]
      · refine ⟨Formula.const (decide ((1 : Equiv.Perm (Fin 5)) = g)), by simp [Formula.size], ?_⟩
        intro x
        have hdrop : (List.ofFn x).drop start = [] := by
          apply List.drop_eq_nil_of_le
          simpa using (Nat.not_lt.mp hlt)
        apply Bool.eq_iff_iff.mpr
        simp [Formula.eval, hdrop]
  | succ h ih =>
    intro start len hlen g
    let len₁ : ℕ := min len (2 ^ h)
    let len₂ : ℕ := len - len₁
    have hlen₁ : len₁ ≤ 2 ^ h := Nat.min_le_right len (2 ^ h)
    have hlen₂ : len₂ ≤ 2 ^ h := by
      have : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
      omega
    have hsum : len₁ + len₂ = len := by
      have : len₁ ≤ len := Nat.min_le_left len (2 ^ h)
      omega
    have hFL : ∀ τ : Equiv.Perm (Fin 5),
        ∃ F : Formula (Fin n),
          F.size ≤ 3 * 512 ^ h ∧
          ∀ x : Fin n → Bool,
            F.eval x =
              decide ((((List.ofFn x).drop start).take len₁).foldl
                (fun p b => p * step b) 1 = τ) :=
      fun τ => ih start len₁ hlen₁ τ
    have hFR : ∀ τ : Equiv.Perm (Fin 5),
        ∃ F : Formula (Fin n),
          F.size ≤ 3 * 512 ^ h ∧
          ∀ x : Fin n → Bool,
            F.eval x =
              decide ((((List.ofFn x).drop (start + len₁)).take len₂).foldl
                (fun p b => p * step b) 1 = τ⁻¹ * g) :=
      fun τ => ih (start + len₁) len₂ hlen₂ (τ⁻¹ * g)
    let FL : Equiv.Perm (Fin 5) → Formula (Fin n) := fun τ => Classical.choose (hFL τ)
    let FR : Equiv.Perm (Fin 5) → Formula (Fin n) := fun τ => Classical.choose (hFR τ)
    have hFL_sz : ∀ τ, (FL τ).size ≤ 3 * 512 ^ h := fun τ => (Classical.choose_spec (hFL τ)).1
    have hFL_ev : ∀ τ x, (FL τ).eval x =
        decide ((((List.ofFn x).drop start).take len₁).foldl (fun p b => p * step b) 1 = τ) :=
      fun τ => (Classical.choose_spec (hFL τ)).2
    have hFR_sz : ∀ τ, (FR τ).size ≤ 3 * 512 ^ h := fun τ => (Classical.choose_spec (hFR τ)).1
    have hFR_ev : ∀ τ x, (FR τ).eval x =
        decide ((((List.ofFn x).drop (start + len₁)).take len₂).foldl
          (fun p b => p * step b) 1 = τ⁻¹ * g) :=
      fun τ => (Classical.choose_spec (hFR τ)).2
    let elems : List (Equiv.Perm (Fin 5)) := (Finset.univ : Finset (Equiv.Perm (Fin 5))).toList
    let fs : List (Formula (Fin n)) := elems.map (fun τ => Formula.and (FL τ) (FR τ))
    have hfs_sz : ∀ F ∈ fs, F.size ≤ 6 * 512 ^ h + 1 := by
      intro F hF
      rcases List.mem_map.mp hF with ⟨τ, _, rfl⟩
      simp only [Formula.size]
      have h1 := hFL_sz τ
      have h2 := hFR_sz τ
      omega
    obtain ⟨F, hF_sz, hF_ev⟩ := orList_formula (6 * 512 ^ h + 1) fs hfs_sz
    have hcard : elems.length = 120 := by
      dsimp only [elems]
      rw [Finset.length_toList, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      decide
    refine ⟨F, ?_, ?_⟩
    · have hlen_fs : fs.length = 120 := by simp [fs, hcard]
      rw [hlen_fs] at hF_sz
      have hpos : 1 ≤ 512 ^ h := Nat.one_le_pow h 512 (by omega)
      have hpow : 512 ^ (h + 1) = 512 * 512 ^ h := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · intro x
      rw [hF_ev x]
      have hsplit : ((List.ofFn x).drop start).take len =
          ((List.ofFn x).drop start).take len₁ ++
          ((List.ofFn x).drop (start + len₁)).take len₂ := by
        rw [← hsum, list_take_add, List.drop_drop]
      rw [hsplit, foldl_mul_append]
      set pL := (((List.ofFn x).drop start).take len₁).foldl (fun p b => p * step b) 1
      set pR := (((List.ofFn x).drop (start + len₁)).take len₂).foldl (fun p b => p * step b) 1
      apply Bool.eq_iff_iff.mpr
      simp only [fs, List.any_map, List.any_eq_true, Function.comp_apply, Formula.eval,
        Bool.and_eq_true, hFL_ev, hFR_ev, decide_eq_true_eq]
      constructor
      · rintro ⟨τ, _, rfl, hR⟩
        change pR = pL⁻¹ * g at hR
        rw [hR, mul_inv_cancel_left]
      · intro hmul
        refine ⟨pL, ?_, rfl, ?_⟩
        · simp [elems]
        · change pR = pL⁻¹ * g
          rw [← hmul, inv_mul_cancel_left]

lemma word_problem_inNC1 (step : Bool → Equiv.Perm (Fin 5)) :
    InNC1 (fun _ x => decide ((List.ofFn x).foldl (fun p b => p * step b) 1 = 1)) := by
  refine ⟨1536, 9, fun n => ?_⟩
  let h : ℕ := Nat.log 2 (n + 1) + 1
  have hn_lt : n + 1 < 2 ^ h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 1)
  have hpow_le : 2 ^ h ≤ 2 * (n + 1) := by
    dsimp only [h]
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
  obtain ⟨F, hF_sz, hF_ev⟩ := indicator_tree (n := n) step h 0 n (by omega) 1
  refine ⟨F, ?_, ?_⟩
  · have h512 : 512 ^ h = (2 ^ h) ^ 9 := by
      have h29 : (512 : ℕ) = 2 ^ 9 := by norm_num
      rw [h29, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    have hbound : (2 ^ h) ^ 9 ≤ (2 * (n + 1)) ^ 9 := Nat.pow_le_pow_left hpow_le 9
    have hmul : (2 * (n + 1)) ^ 9 = 512 * (n + 1) ^ 9 := by ring
    calc F.size
        ≤ 3 * 512 ^ h := hF_sz
      _ = 3 * (2 ^ h) ^ 9 := by rw [h512]
      _ ≤ 3 * (2 * (n + 1)) ^ 9 := Nat.mul_le_mul_left 3 hbound
      _ = 3 * (512 * (n + 1) ^ 9) := by rw [hmul]
      _ = 1536 * (n + 1) ^ 9 := by ring
  · intro x
    have htake : ((List.ofFn x).drop 0).take n = List.ofFn x := by
      simp [List.take_of_length_le]
    have hx := hF_ev x
    rw [htake] at hx
    exact hx

end WordProblemInNC1

theorem main : H1 → H2 → type_of% @OMA.S_tc0_vs_nc1.main := by
  intro h1 h2
  let step : Bool → Equiv.Perm (Fin 5) :=
    fun b => if b then Equiv.addRight (1 : Fin 5) else Equiv.swap 0 1
  let W : (n : ℕ) → (Fin n → Bool) → Bool :=
    fun _ x => decide ((List.ofFn x).foldl (fun p b => p * step b) 1 = 1)
  refine ⟨W, word_problem_inNC1 step, ?_⟩
  intro htc0
  rcases h2 with ⟨r, hr, hlb⟩
  obtain ⟨d, c, hub⟩ := h1 htc0 r hr
  obtain ⟨n, hno⟩ := hlb d c
  obtain ⟨C, hval, hdep, hsz, hev⟩ := hub n
  obtain ⟨x, hneq⟩ := hno C hval hdep hsz
  exact hneq (hev x)

end OMA.R_tc0_vs_nc1_R2
