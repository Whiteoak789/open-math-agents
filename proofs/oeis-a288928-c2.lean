import OMAStatements.S_oeis_a288928_c2

namespace OMA_Aux_288928

open Filter Topology OMA.S_oeis_a288928_c2

inductive X | O | a | b | c | d | e

def dl : X → List ℕ
  | .O => [1]
  | .a => [1, 0, 0, 0]
  | .b => [1, 0, 0, 0]
  | .c => [1, 0, 0, 0, 0]
  | .d => [1, 0, 0, 0, 0, 0, 0]
  | .e => [1, 0, 0, 0, 0, 0, 0, 0]

def sig : X → List X
  | .O => [.a]
  | .a => [.O, .b]
  | .b => [.O, .d]
  | .c => [.O, .e]
  | .d => [.O, .b, .c]
  | .e => [.O, .b, .b, .b]

def dec : List X → List ℕ
  | [] => []
  | x :: w => dl x ++ dec w

def Sub (w : List X) : List X := w.flatMap sig

@[simp] lemma dec_nil : dec [] = [] := rfl
@[simp] lemma dec_cons (x : X) (w : List X) : dec (x :: w) = dl x ++ dec w := rfl
@[simp] lemma dec_append (u v : List X) : dec (u ++ v) = dec u ++ dec v := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [ih]
@[simp] lemma Sub_nil : Sub [] = [] := rfl
@[simp] lemma Sub_cons (x : X) (w : List X) : Sub (x :: w) = sig x ++ Sub w := by simp [Sub]
@[simp] lemma Sub_append (u v : List X) : Sub (u ++ v) = Sub u ++ Sub v := by simp [Sub]

/-- does the next letter have to be `O`? -/
def nx : X → Bool
  | .O => false
  | .a => true
  | .b => false
  | .c => false
  | .d => true
  | .e => true

def isO : X → Bool
  | .O => true
  | _ => false

def ok : Bool → List X → Prop
  | t, [] => t = false
  | t, x :: w => isO x = t ∧ ok (nx x) w

def G : List ℕ := [1, 0, 0, 0]

lemma stepG : step G = [0, 0, 0, 1, 1, 0, 0, 0] := by simp [G, step]

lemma ok_head (w : List X) (t : Bool) : ∃ r, dec w ++ G = 1 :: r := by
  cases w with
  | nil => exact ⟨_, rfl⟩
  | cons x w => cases x <;> exact ⟨_, rfl⟩

lemma ok_true (w : List X) (h : ok true w) : ∃ r, w = .O :: r ∧ ok false r := by
  cases w with
  | nil => simp [ok] at h
  | cons x w => cases x <;> simp_all [ok, isO, nx]

lemma headF (w : List X) (h : ok false w) : ∃ r, dec w ++ G = 1 :: 0 :: r := by
  cases w with
  | nil => exact ⟨_, rfl⟩
  | cons x w => cases x <;> first | (simp [ok, isO] at h; done) | exact ⟨_, rfl⟩

lemma step_dec (w : List X) :
    (ok false w → step (dec w ++ G) = 0 :: 0 :: 0 :: (dec (Sub w ++ [.O]) ++ G)) ∧
    (ok true w → step (dec w ++ G) = dec (Sub w ++ [.O]) ++ G) := by
  induction w with
  | nil => simp [ok, stepG, G, dl, step]
  | cons x w ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨r, hr⟩ := ok_head w true
    constructor
    · intro h
      cases x
      · simp [ok, isO] at h
      · have := ih2 h.2
        simp [dl, sig, step, this]
      · have := ih1 h.2
        simp [dl, sig, step, this]
      · have := ih1 h.2
        simp only [hr] at this
        simp [dl, sig, step, hr, this]
      · have := ih2 h.2
        simp only [hr] at this
        simp [dl, sig, step, hr, this]
      · have := ih2 h.2
        simp [dl, sig, step, this]
    · intro h
      cases x
      · have := ih1 h.2
        obtain ⟨r, hr⟩ := headF w h.2
        simp only [hr] at this
        simp [dl, sig, step, hr, this]
      all_goals simp [ok, isO] at h

lemma ok_sub (w : List X) :
    (ok false w → ok true (Sub w ++ [.O])) ∧ (ok true w → ok false (Sub w ++ [.O])) := by
  induction w with
  | nil => simp [ok, isO, nx]
  | cons x w ih => cases x <;> simp_all [ok, isO, nx, sig]

def T : ℕ → List X
  | 0 => []
  | j + 1 => .c :: (Sub (Sub (T j)) ++ [.a, .O])

lemma T_eq (j : ℕ) : T (j + 1) = .c :: (Sub (Sub (T j) ++ [.O]) ++ [.O]) := by simp [T, sig]

lemma ok_T (j : ℕ) : ok false (T j) := by
  induction j with
  | zero => simp [T, ok]
  | succ j ih =>
    rw [T_eq]
    exact ⟨rfl, (ok_sub _).2 ((ok_sub _).1 ih)⟩

lemma iter_T (j : ℕ) : iter (2 * j + 1) = dec (T j) ++ G := by
  induction j with
  | zero => simp [iter, step, T, G]
  | succ j ih =>
    have e : iter (2 * (j + 1) + 1) = step (step (iter (2 * j + 1))) := rfl
    rw [e, ih, (step_dec _).1 (ok_T j), T_eq]
    have h1 := (ok_sub _).1 (ok_T j)
    have h2 := (step_dec _).2 h1
    obtain ⟨r, hr, -⟩ := ok_true _ h1
    rw [hr] at h2 ⊢
    simp only [dec_cons, dl, List.cons_append, List.nil_append] at h2 ⊢
    simp [step, h2]

lemma T_next (j : ℕ) : ∃ y s, isO y = false ∧ T (j + 1) = T j ++ y :: s := by
  induction j with
  | zero => exact ⟨.c, [.a, .O], rfl, rfl⟩
  | succ j ih =>
    obtain ⟨y, s, hy, h⟩ := ih
    have : ∃ y' r, isO y' = false ∧ Sub (sig y) = .a :: .O :: y' :: r := by
      cases y
      · simp [isO] at hy
      all_goals exact ⟨_, _, rfl, rfl⟩
    obtain ⟨y', r, hy', hr⟩ := this
    refine ⟨y', r ++ Sub (Sub s) ++ [.a, .O], hy', ?_⟩
    have e1 : T (j + 1 + 1) = .c :: (Sub (Sub (T j ++ y :: s)) ++ [.a, .O]) := by rw [← h]; rfl
    have e2 : T (j + 1) = .c :: (Sub (Sub (T j)) ++ [.a, .O]) := rfl
    rw [e1, e2]
    simp [hr]

lemma D_next (j : ℕ) : dec (T j) ++ G <+: dec (T (j + 1)) ++ G := by
  obtain ⟨y, s, hy, h⟩ := T_next j
  rw [h]
  have : ∃ r, dl y = G ++ r := by
    cases y
    · simp [isO] at hy
    all_goals exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := this
  exact ⟨r ++ dec s ++ G, by simp [hr]⟩

lemma D_mono {i j : ℕ} (h : i ≤ j) : dec (T i) ++ G <+: dec (T j) ++ G := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih => exact ih.trans (D_next j)

lemma len_dl (x : X) : 1 ≤ (dl x).length ∧ (dl x).length ≤ 8 := by cases x <;> simp [dl]

lemma len_dec (w : List X) : w.length ≤ (dec w).length ∧ (dec w).length ≤ 8 * w.length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have := len_dl x
    simp only [dec_cons, List.length_append, List.length_cons]; omega

lemma len_Sub (w : List X) : w.length ≤ (Sub w).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    have : 1 ≤ (sig x).length := by cases x <;> simp [sig]
    simp only [Sub_cons, List.length_append, List.length_cons]; omega

lemma len_T (j : ℕ) : j ≤ (T j).length := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := len_Sub (T j)
    have h2 := len_Sub (Sub (T j))
    simp only [T, List.length_append, List.length_cons]; omega

lemma getD_pre {u v : List ℕ} (h : u <+: v) {i : ℕ} (hi : i < u.length) :
    v.getD i 0 = u.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

lemma W_eq (i j : ℕ) (h : i < (dec (T j) ++ G).length) : W i = (dec (T j) ++ G).getD i 0 := by
  have h1 : i < (dec (T (i + 1)) ++ G).length := by
    have := len_T (i + 1)
    have := len_dec (T (i + 1))
    simp only [List.length_append]; omega
  rw [W, iter_T, ← getD_pre (D_mono (le_max_left (i + 1) j)) h1,
    getD_pre (D_mono (le_max_right (i + 1) j)) h]

lemma count_dec (w : List X) : (dec w).count 1 = w.length := by
  induction w with
  | nil => simp
  | cons x w ih => cases x <;> simp [dl, ih, List.count_cons] <;> omega

lemma count_pre (p : ℕ → ℕ) (u : List ℕ) (h : ∀ i < u.length, p i = u.getD i 0) :
    Nat.count (fun i => p i = 1) u.length = u.count 1 := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u x ih =>
    have h1 := ih (fun i hi => by
      rw [h i (by simp; omega)]; exact List.getD_append _ _ _ _ hi)
    have h2 := h u.length (by simp)
    rw [List.length_append, List.length_singleton, Nat.count_succ, h1, h2]
    simp [List.count_append, List.count_singleton]

lemma a_eq (j k : ℕ) (h : k < (T j).length) :
    a (k + 1) = (dec ((T j).take k)).length + 1 := by
  have e : T j = (T j).take k ++ (T j)[k] :: (T j).drop (k + 1) := by simp
  obtain ⟨r, hr⟩ : ∃ r, dl (T j)[k] = 1 :: r := by cases (T j)[k] <;> exact ⟨_, rfl⟩
  have e2 : dec (T j) ++ G = dec ((T j).take k) ++ 1 :: (r ++ dec ((T j).drop (k + 1)) ++ G) := by
    have := congrArg (fun w => dec w ++ G) e
    simp only [dec_append, dec_cons, hr, List.cons_append, List.append_assoc] at this ⊢
    exact this
  have hW : ∀ i, i ≤ (dec ((T j).take k)).length → W i = (dec (T j) ++ G).getD i 0 := by
    intro i hi
    apply W_eq
    rw [e2]; simp; omega
  have hc := count_pre W (dec ((T j).take k)) (fun i hi => by
    rw [hW i hi.le, e2]; exact List.getD_append _ _ _ _ hi)
  rw [count_dec, List.length_take, min_eq_left h.le] at hc
  have h1 : W (dec ((T j).take k)).length = 1 := by
    rw [hW _ le_rfl, e2]; simp
  have := Nat.nth_count (p := fun i => W i = 1) h1
  rw [hc] at this
  simp only [a, Nat.add_sub_cancel]
  rw [this]

/-! ### iterated images -/

def P : ℕ → X → List X
  | 0, x => [x]
  | n + 1, x => (sig x).flatMap (P n)

lemma flat_P (n : ℕ) (w : List X) : (Sub w).flatMap (P n) = w.flatMap (P (n + 1)) := by
  simp [Sub, List.flatMap_assoc, P]

lemma Sub_P (n : ℕ) (x : X) : Sub (P n x) = P (n + 1) x := by
  induction n generalizing x with
  | zero => simp [P, Sub]
  | succ n ih =>
    rw [P, P, Sub, List.flatMap_assoc]
    congr 1
    funext y
    exact ih y

lemma Sub_flat (n : ℕ) (w : List X) : Sub (w.flatMap (P n)) = w.flatMap (P (n + 1)) := by
  rw [Sub, List.flatMap_assoc]
  congr 1
  funext y
  exact Sub_P n y

lemma T_split (n : ℕ) : ∃ u, ∀ j, ∃ v, T (j + n) = u ++ ((T j).flatMap (P (2 * n)) ++ v) := by
  induction n with
  | zero => exact ⟨[], fun j => ⟨[], by simp [P]⟩⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨.c :: Sub (Sub u), fun j => ?_⟩
    obtain ⟨v, hv⟩ := hu j
    refine ⟨Sub (Sub v) ++ [.a, .O], ?_⟩
    rw [show j + (n + 1) = (j + n) + 1 from rfl, T, hv]
    simp only [Sub_append, Sub_flat, show 2 * (n + 1) = 2 * n + 1 + 1 from rfl]
    simp

noncomputable def uu (n : ℕ) (x : X) : ℝ := (P n x).length
noncomputable def ll (n : ℕ) (x : X) : ℝ := (dec (P n x)).length

lemma uuO (n) : uu (n + 1) .O = uu n .a := by simp [uu, P, sig]
lemma uua (n) : uu (n + 1) .a = uu n .O + uu n .b := by simp [uu, P, sig]
lemma uub (n) : uu (n + 1) .b = uu n .O + uu n .d := by simp [uu, P, sig]
lemma uuc (n) : uu (n + 1) .c = uu n .O + uu n .e := by simp [uu, P, sig]
lemma uud (n) : uu (n + 1) .d = uu n .O + uu n .b + uu n .c := by simp [uu, P, sig, add_assoc]
lemma uue (n) : uu (n + 1) .e = uu n .O + uu n .b + uu n .b + uu n .b := by
  simp [uu, P, sig, add_assoc]
lemma llO (n) : ll (n + 1) .O = ll n .a := by simp [ll, P, sig]
lemma lla (n) : ll (n + 1) .a = ll n .O + ll n .b := by simp [ll, P, sig]
lemma llb (n) : ll (n + 1) .b = ll n .O + ll n .d := by simp [ll, P, sig]
lemma llc (n) : ll (n + 1) .c = ll n .O + ll n .e := by simp [ll, P, sig]
lemma lld (n) : ll (n + 1) .d = ll n .O + ll n .b + ll n .c := by simp [ll, P, sig, add_assoc]
lemma lle (n) : ll (n + 1) .e = ll n .O + ll n .b + ll n .b + ll n .b := by
  simp [ll, P, sig, add_assoc]

lemma stepD (uO ua ub uc ud ue lO la lb lc ld le t : ℝ)
    (h : |lO * ua - la * uO| ≤ 14 * t ∧
    |lO * ub - lb * uO| ≤ 9 * t ∧
    |lO * uc - lc * uO| ≤ 7 * t ∧
    |lO * ud - ld * uO| ≤ 26 * t ∧
    |lO * ue - le * uO| ≤ 33 * t ∧
    |la * ub - lb * ua| ≤ 29 * t ∧
    |la * uc - lc * ua| ≤ 37 * t ∧
    |la * ud - ld * ua| ≤ 13 * t ∧
    |la * ue - le * ua| ≤ 6 * t ∧
    |lb * uc - lc * ub| ≤ 33 * t ∧
    |lb * ud - ld * ub| ≤ 53 * t ∧
    |lb * ue - le * ub| ≤ 69 * t ∧
    |lc * ud - ld * uc| ≤ 67 * t ∧
    |lc * ue - le * uc| ≤ 87 * t ∧
    |ld * ue - le * ud| ≤ 40 * t) :
    |(la) * (uO + ub) - (lO + lb) * (ua)| ≤ 14 * (3.1 * t) ∧
    |(la) * (uO + ud) - (lO + ld) * (ua)| ≤ 9 * (3.1 * t) ∧
    |(la) * (uO + ue) - (lO + le) * (ua)| ≤ 7 * (3.1 * t) ∧
    |(la) * (uO + ub + uc) - (lO + lb + lc) * (ua)| ≤ 26 * (3.1 * t) ∧
    |(la) * (uO + ub + ub + ub) - (lO + lb + lb + lb) * (ua)| ≤ 33 * (3.1 * t) ∧
    |(lO + lb) * (uO + ud) - (lO + ld) * (uO + ub)| ≤ 29 * (3.1 * t) ∧
    |(lO + lb) * (uO + ue) - (lO + le) * (uO + ub)| ≤ 37 * (3.1 * t) ∧
    |(lO + lb) * (uO + ub + uc) - (lO + lb + lc) * (uO + ub)| ≤ 13 * (3.1 * t) ∧
    |(lO + lb) * (uO + ub + ub + ub) - (lO + lb + lb + lb) * (uO + ub)| ≤ 6 * (3.1 * t) ∧
    |(lO + ld) * (uO + ue) - (lO + le) * (uO + ud)| ≤ 33 * (3.1 * t) ∧
    |(lO + ld) * (uO + ub + uc) - (lO + lb + lc) * (uO + ud)| ≤ 53 * (3.1 * t) ∧
    |(lO + ld) * (uO + ub + ub + ub) - (lO + lb + lb + lb) * (uO + ud)| ≤ 69 * (3.1 * t) ∧
    |(lO + le) * (uO + ub + uc) - (lO + lb + lc) * (uO + ue)| ≤ 67 * (3.1 * t) ∧
    |(lO + le) * (uO + ub + ub + ub) - (lO + lb + lb + lb) * (uO + ue)| ≤ 87 * (3.1 * t) ∧
    |(lO + lb + lc) * (uO + ub + ub + ub) - (lO + lb + lb + lb) * (uO + ub + uc)| ≤ 40 * (3.1 * t) := by
  simp only [abs_le] at h ⊢
  obtain ⟨⟨h0, k0⟩, ⟨h1, k1⟩, ⟨h2, k2⟩, ⟨h3, k3⟩, ⟨h4, k4⟩, ⟨h5, k5⟩, ⟨h6, k6⟩, ⟨h7, k7⟩, ⟨h8, k8⟩, ⟨h9, k9⟩, ⟨h10, k10⟩, ⟨h11, k11⟩, ⟨h12, k12⟩, ⟨h13, k13⟩, ⟨h14, k14⟩⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [h0, k0, h1, k1, h2, k2, h3, k3, h4, k4, h5, k5, h6, k6, h7, k7, h8, k8, h9, k9, h10, k10, h11, k11, h12, k12, h13, k13, h14, k14]


lemma allD (n : ℕ) :
    |ll n .O * uu n .a - ll n .a * uu n .O| ≤ 14 * 3.1 ^ n ∧
    |ll n .O * uu n .b - ll n .b * uu n .O| ≤ 9 * 3.1 ^ n ∧
    |ll n .O * uu n .c - ll n .c * uu n .O| ≤ 7 * 3.1 ^ n ∧
    |ll n .O * uu n .d - ll n .d * uu n .O| ≤ 26 * 3.1 ^ n ∧
    |ll n .O * uu n .e - ll n .e * uu n .O| ≤ 33 * 3.1 ^ n ∧
    |ll n .a * uu n .b - ll n .b * uu n .a| ≤ 29 * 3.1 ^ n ∧
    |ll n .a * uu n .c - ll n .c * uu n .a| ≤ 37 * 3.1 ^ n ∧
    |ll n .a * uu n .d - ll n .d * uu n .a| ≤ 13 * 3.1 ^ n ∧
    |ll n .a * uu n .e - ll n .e * uu n .a| ≤ 6 * 3.1 ^ n ∧
    |ll n .b * uu n .c - ll n .c * uu n .b| ≤ 33 * 3.1 ^ n ∧
    |ll n .b * uu n .d - ll n .d * uu n .b| ≤ 53 * 3.1 ^ n ∧
    |ll n .b * uu n .e - ll n .e * uu n .b| ≤ 69 * 3.1 ^ n ∧
    |ll n .c * uu n .d - ll n .d * uu n .c| ≤ 67 * 3.1 ^ n ∧
    |ll n .c * uu n .e - ll n .e * uu n .c| ≤ 87 * 3.1 ^ n ∧
    |ll n .d * uu n .e - ll n .e * uu n .d| ≤ 40 * 3.1 ^ n := by
  induction n with
  | zero => simp only [uu, ll, P, dec, dl]; norm_num
  | succ n ih =>
    have h := stepD _ _ _ _ _ _ _ _ _ _ _ _ _ ih
    simp only [uuO, uua, uub, uuc, uud, uue, llO, lla, llb, llc, lld, lle, pow_succ, mul_comm ((3.1:ℝ) ^ n)]
    exact h


lemma val20 : uu 20 .O = 103444 ∧ uu 20 .a = 190795 ∧ uu 20 .b = 249067 ∧ uu 20 .c = 305566 ∧ uu 20 .d = 356217 ∧ uu 20 .e = 460469 ∧ ll 20 .O = 365213 ∧ ll 20 .a = 674454 ∧ ll 20 .b = 879724 ∧ ll 20 .c = 1079265 ∧ ll 20 .d = 1259131 ∧ ll 20 .e = 1627578 := by
  have e0 : uu 0 .O = 1 ∧ uu 0 .a = 1 ∧ uu 0 .b = 1 ∧ uu 0 .c = 1 ∧ uu 0 .d = 1 ∧ uu 0 .e = 1 ∧ ll 0 .O = 1 ∧ ll 0 .a = 4 ∧ ll 0 .b = 4 ∧ ll 0 .c = 5 ∧ ll 0 .d = 7 ∧ ll 0 .e = 8 := by
    simp only [uu, ll, P, dec, dl]; norm_num
  have e1 : uu 1 .O = 1 ∧ uu 1 .a = 2 ∧ uu 1 .b = 2 ∧ uu 1 .c = 2 ∧ uu 1 .d = 3 ∧ uu 1 .e = 4 ∧ ll 1 .O = 4 ∧ ll 1 .a = 5 ∧ ll 1 .b = 8 ∧ ll 1 .c = 9 ∧ ll 1 .d = 10 ∧ ll 1 .e = 13 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e0
    exact ⟨(uuO 0).trans (by rw [q1]),
      (uua 0).trans (by rw [q0, q2]; norm_num),
      (uub 0).trans (by rw [q0, q4]; norm_num),
      (uuc 0).trans (by rw [q0, q5]; norm_num),
      (uud 0).trans (by rw [q0, q2, q3]; norm_num),
      (uue 0).trans (by rw [q0, q2]; norm_num),
      (llO 0).trans (by rw [q7]),
      (lla 0).trans (by rw [q6, q8]; norm_num),
      (llb 0).trans (by rw [q6, q10]; norm_num),
      (llc 0).trans (by rw [q6, q11]; norm_num),
      (lld 0).trans (by rw [q6, q8, q9]; norm_num),
      (lle 0).trans (by rw [q6, q8]; norm_num)⟩
  have e2 : uu 2 .O = 2 ∧ uu 2 .a = 3 ∧ uu 2 .b = 4 ∧ uu 2 .c = 5 ∧ uu 2 .d = 5 ∧ uu 2 .e = 7 ∧ ll 2 .O = 5 ∧ ll 2 .a = 12 ∧ ll 2 .b = 14 ∧ ll 2 .c = 17 ∧ ll 2 .d = 21 ∧ ll 2 .e = 28 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e1
    exact ⟨(uuO 1).trans (by rw [q1]),
      (uua 1).trans (by rw [q0, q2]; norm_num),
      (uub 1).trans (by rw [q0, q4]; norm_num),
      (uuc 1).trans (by rw [q0, q5]; norm_num),
      (uud 1).trans (by rw [q0, q2, q3]; norm_num),
      (uue 1).trans (by rw [q0, q2]; norm_num),
      (llO 1).trans (by rw [q7]),
      (lla 1).trans (by rw [q6, q8]; norm_num),
      (llb 1).trans (by rw [q6, q10]; norm_num),
      (llc 1).trans (by rw [q6, q11]; norm_num),
      (lld 1).trans (by rw [q6, q8, q9]; norm_num),
      (lle 1).trans (by rw [q6, q8]; norm_num)⟩
  have e3 : uu 3 .O = 3 ∧ uu 3 .a = 6 ∧ uu 3 .b = 7 ∧ uu 3 .c = 9 ∧ uu 3 .d = 11 ∧ uu 3 .e = 14 ∧ ll 3 .O = 12 ∧ ll 3 .a = 19 ∧ ll 3 .b = 26 ∧ ll 3 .c = 33 ∧ ll 3 .d = 36 ∧ ll 3 .e = 47 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e2
    exact ⟨(uuO 2).trans (by rw [q1]),
      (uua 2).trans (by rw [q0, q2]; norm_num),
      (uub 2).trans (by rw [q0, q4]; norm_num),
      (uuc 2).trans (by rw [q0, q5]; norm_num),
      (uud 2).trans (by rw [q0, q2, q3]; norm_num),
      (uue 2).trans (by rw [q0, q2]; norm_num),
      (llO 2).trans (by rw [q7]),
      (lla 2).trans (by rw [q6, q8]; norm_num),
      (llb 2).trans (by rw [q6, q10]; norm_num),
      (llc 2).trans (by rw [q6, q11]; norm_num),
      (lld 2).trans (by rw [q6, q8, q9]; norm_num),
      (lle 2).trans (by rw [q6, q8]; norm_num)⟩
  have e4 : uu 4 .O = 6 ∧ uu 4 .a = 10 ∧ uu 4 .b = 14 ∧ uu 4 .c = 17 ∧ uu 4 .d = 19 ∧ uu 4 .e = 24 ∧ ll 4 .O = 19 ∧ ll 4 .a = 38 ∧ ll 4 .b = 48 ∧ ll 4 .c = 59 ∧ ll 4 .d = 71 ∧ ll 4 .e = 90 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e3
    exact ⟨(uuO 3).trans (by rw [q1]),
      (uua 3).trans (by rw [q0, q2]; norm_num),
      (uub 3).trans (by rw [q0, q4]; norm_num),
      (uuc 3).trans (by rw [q0, q5]; norm_num),
      (uud 3).trans (by rw [q0, q2, q3]; norm_num),
      (uue 3).trans (by rw [q0, q2]; norm_num),
      (llO 3).trans (by rw [q7]),
      (lla 3).trans (by rw [q6, q8]; norm_num),
      (llb 3).trans (by rw [q6, q10]; norm_num),
      (llc 3).trans (by rw [q6, q11]; norm_num),
      (lld 3).trans (by rw [q6, q8, q9]; norm_num),
      (lle 3).trans (by rw [q6, q8]; norm_num)⟩
  have e5 : uu 5 .O = 10 ∧ uu 5 .a = 20 ∧ uu 5 .b = 25 ∧ uu 5 .c = 30 ∧ uu 5 .d = 37 ∧ uu 5 .e = 48 ∧ ll 5 .O = 38 ∧ ll 5 .a = 67 ∧ ll 5 .b = 90 ∧ ll 5 .c = 109 ∧ ll 5 .d = 126 ∧ ll 5 .e = 163 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e4
    exact ⟨(uuO 4).trans (by rw [q1]),
      (uua 4).trans (by rw [q0, q2]; norm_num),
      (uub 4).trans (by rw [q0, q4]; norm_num),
      (uuc 4).trans (by rw [q0, q5]; norm_num),
      (uud 4).trans (by rw [q0, q2, q3]; norm_num),
      (uue 4).trans (by rw [q0, q2]; norm_num),
      (llO 4).trans (by rw [q7]),
      (lla 4).trans (by rw [q6, q8]; norm_num),
      (llb 4).trans (by rw [q6, q10]; norm_num),
      (llc 4).trans (by rw [q6, q11]; norm_num),
      (lld 4).trans (by rw [q6, q8, q9]; norm_num),
      (lle 4).trans (by rw [q6, q8]; norm_num)⟩
  have e6 : uu 6 .O = 20 ∧ uu 6 .a = 35 ∧ uu 6 .b = 47 ∧ uu 6 .c = 58 ∧ uu 6 .d = 65 ∧ uu 6 .e = 85 ∧ ll 6 .O = 67 ∧ ll 6 .a = 128 ∧ ll 6 .b = 164 ∧ ll 6 .c = 201 ∧ ll 6 .d = 237 ∧ ll 6 .e = 308 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e5
    exact ⟨(uuO 5).trans (by rw [q1]),
      (uua 5).trans (by rw [q0, q2]; norm_num),
      (uub 5).trans (by rw [q0, q4]; norm_num),
      (uuc 5).trans (by rw [q0, q5]; norm_num),
      (uud 5).trans (by rw [q0, q2, q3]; norm_num),
      (uue 5).trans (by rw [q0, q2]; norm_num),
      (llO 5).trans (by rw [q7]),
      (lla 5).trans (by rw [q6, q8]; norm_num),
      (llb 5).trans (by rw [q6, q10]; norm_num),
      (llc 5).trans (by rw [q6, q11]; norm_num),
      (lld 5).trans (by rw [q6, q8, q9]; norm_num),
      (lle 5).trans (by rw [q6, q8]; norm_num)⟩
  have e7 : uu 7 .O = 35 ∧ uu 7 .a = 67 ∧ uu 7 .b = 85 ∧ uu 7 .c = 105 ∧ uu 7 .d = 125 ∧ uu 7 .e = 161 ∧ ll 7 .O = 128 ∧ ll 7 .a = 231 ∧ ll 7 .b = 304 ∧ ll 7 .c = 375 ∧ ll 7 .d = 432 ∧ ll 7 .e = 559 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e6
    exact ⟨(uuO 6).trans (by rw [q1]),
      (uua 6).trans (by rw [q0, q2]; norm_num),
      (uub 6).trans (by rw [q0, q4]; norm_num),
      (uuc 6).trans (by rw [q0, q5]; norm_num),
      (uud 6).trans (by rw [q0, q2, q3]; norm_num),
      (uue 6).trans (by rw [q0, q2]; norm_num),
      (llO 6).trans (by rw [q7]),
      (lla 6).trans (by rw [q6, q8]; norm_num),
      (llb 6).trans (by rw [q6, q10]; norm_num),
      (llc 6).trans (by rw [q6, q11]; norm_num),
      (lld 6).trans (by rw [q6, q8, q9]; norm_num),
      (lle 6).trans (by rw [q6, q8]; norm_num)⟩
  have e8 : uu 8 .O = 67 ∧ uu 8 .a = 120 ∧ uu 8 .b = 160 ∧ uu 8 .c = 196 ∧ uu 8 .d = 225 ∧ uu 8 .e = 290 ∧ ll 8 .O = 231 ∧ ll 8 .a = 432 ∧ ll 8 .b = 560 ∧ ll 8 .c = 687 ∧ ll 8 .d = 807 ∧ ll 8 .e = 1040 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e7
    exact ⟨(uuO 7).trans (by rw [q1]),
      (uua 7).trans (by rw [q0, q2]; norm_num),
      (uub 7).trans (by rw [q0, q4]; norm_num),
      (uuc 7).trans (by rw [q0, q5]; norm_num),
      (uud 7).trans (by rw [q0, q2, q3]; norm_num),
      (uue 7).trans (by rw [q0, q2]; norm_num),
      (llO 7).trans (by rw [q7]),
      (lla 7).trans (by rw [q6, q8]; norm_num),
      (llb 7).trans (by rw [q6, q10]; norm_num),
      (llc 7).trans (by rw [q6, q11]; norm_num),
      (lld 7).trans (by rw [q6, q8, q9]; norm_num),
      (lle 7).trans (by rw [q6, q8]; norm_num)⟩
  have e9 : uu 9 .O = 120 ∧ uu 9 .a = 227 ∧ uu 9 .b = 292 ∧ uu 9 .c = 357 ∧ uu 9 .d = 423 ∧ uu 9 .e = 547 ∧ ll 9 .O = 432 ∧ ll 9 .a = 791 ∧ ll 9 .b = 1038 ∧ ll 9 .c = 1271 ∧ ll 9 .d = 1478 ∧ ll 9 .e = 1911 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e8
    exact ⟨(uuO 8).trans (by rw [q1]),
      (uua 8).trans (by rw [q0, q2]; norm_num),
      (uub 8).trans (by rw [q0, q4]; norm_num),
      (uuc 8).trans (by rw [q0, q5]; norm_num),
      (uud 8).trans (by rw [q0, q2, q3]; norm_num),
      (uue 8).trans (by rw [q0, q2]; norm_num),
      (llO 8).trans (by rw [q7]),
      (lla 8).trans (by rw [q6, q8]; norm_num),
      (llb 8).trans (by rw [q6, q10]; norm_num),
      (llc 8).trans (by rw [q6, q11]; norm_num),
      (lld 8).trans (by rw [q6, q8, q9]; norm_num),
      (lle 8).trans (by rw [q6, q8]; norm_num)⟩
  have e10 : uu 10 .O = 227 ∧ uu 10 .a = 412 ∧ uu 10 .b = 543 ∧ uu 10 .c = 667 ∧ uu 10 .d = 769 ∧ uu 10 .e = 996 ∧ ll 10 .O = 791 ∧ ll 10 .a = 1470 ∧ ll 10 .b = 1910 ∧ ll 10 .c = 2343 ∧ ll 10 .d = 2741 ∧ ll 10 .e = 3546 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e9
    exact ⟨(uuO 9).trans (by rw [q1]),
      (uua 9).trans (by rw [q0, q2]; norm_num),
      (uub 9).trans (by rw [q0, q4]; norm_num),
      (uuc 9).trans (by rw [q0, q5]; norm_num),
      (uud 9).trans (by rw [q0, q2, q3]; norm_num),
      (uue 9).trans (by rw [q0, q2]; norm_num),
      (llO 9).trans (by rw [q7]),
      (lla 9).trans (by rw [q6, q8]; norm_num),
      (llb 9).trans (by rw [q6, q10]; norm_num),
      (llc 9).trans (by rw [q6, q11]; norm_num),
      (lld 9).trans (by rw [q6, q8, q9]; norm_num),
      (lle 9).trans (by rw [q6, q8]; norm_num)⟩
  have e11 : uu 11 .O = 412 ∧ uu 11 .a = 770 ∧ uu 11 .b = 996 ∧ uu 11 .c = 1223 ∧ uu 11 .d = 1437 ∧ uu 11 .e = 1856 ∧ ll 11 .O = 1470 ∧ ll 11 .a = 2701 ∧ ll 11 .b = 3532 ∧ ll 11 .c = 4337 ∧ ll 11 .d = 5044 ∧ ll 11 .e = 6521 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e10
    exact ⟨(uuO 10).trans (by rw [q1]),
      (uua 10).trans (by rw [q0, q2]; norm_num),
      (uub 10).trans (by rw [q0, q4]; norm_num),
      (uuc 10).trans (by rw [q0, q5]; norm_num),
      (uud 10).trans (by rw [q0, q2, q3]; norm_num),
      (uue 10).trans (by rw [q0, q2]; norm_num),
      (llO 10).trans (by rw [q7]),
      (lla 10).trans (by rw [q6, q8]; norm_num),
      (llb 10).trans (by rw [q6, q10]; norm_num),
      (llc 10).trans (by rw [q6, q11]; norm_num),
      (lld 10).trans (by rw [q6, q8, q9]; norm_num),
      (lle 10).trans (by rw [q6, q8]; norm_num)⟩
  have e12 : uu 12 .O = 770 ∧ uu 12 .a = 1408 ∧ uu 12 .b = 1849 ∧ uu 12 .c = 2268 ∧ uu 12 .d = 2631 ∧ uu 12 .e = 3400 ∧ ll 12 .O = 2701 ∧ ll 12 .a = 5002 ∧ ll 12 .b = 6514 ∧ ll 12 .c = 7991 ∧ ll 12 .d = 9339 ∧ ll 12 .e = 12066 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e11
    exact ⟨(uuO 11).trans (by rw [q1]),
      (uua 11).trans (by rw [q0, q2]; norm_num),
      (uub 11).trans (by rw [q0, q4]; norm_num),
      (uuc 11).trans (by rw [q0, q5]; norm_num),
      (uud 11).trans (by rw [q0, q2, q3]; norm_num),
      (uue 11).trans (by rw [q0, q2]; norm_num),
      (llO 11).trans (by rw [q7]),
      (lla 11).trans (by rw [q6, q8]; norm_num),
      (llb 11).trans (by rw [q6, q10]; norm_num),
      (llc 11).trans (by rw [q6, q11]; norm_num),
      (lld 11).trans (by rw [q6, q8, q9]; norm_num),
      (lle 11).trans (by rw [q6, q8]; norm_num)⟩
  have e13 : uu 13 .O = 1408 ∧ uu 13 .a = 2619 ∧ uu 13 .b = 3401 ∧ uu 13 .c = 4170 ∧ uu 13 .d = 4887 ∧ uu 13 .e = 6317 ∧ ll 13 .O = 5002 ∧ ll 13 .a = 9215 ∧ ll 13 .b = 12040 ∧ ll 13 .c = 14767 ∧ ll 13 .d = 17206 ∧ ll 13 .e = 22243 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e12
    exact ⟨(uuO 12).trans (by rw [q1]),
      (uua 12).trans (by rw [q0, q2]; norm_num),
      (uub 12).trans (by rw [q0, q4]; norm_num),
      (uuc 12).trans (by rw [q0, q5]; norm_num),
      (uud 12).trans (by rw [q0, q2, q3]; norm_num),
      (uue 12).trans (by rw [q0, q2]; norm_num),
      (llO 12).trans (by rw [q7]),
      (lla 12).trans (by rw [q6, q8]; norm_num),
      (llb 12).trans (by rw [q6, q10]; norm_num),
      (llc 12).trans (by rw [q6, q11]; norm_num),
      (lld 12).trans (by rw [q6, q8, q9]; norm_num),
      (lle 12).trans (by rw [q6, q8]; norm_num)⟩
  have e14 : uu 14 .O = 2619 ∧ uu 14 .a = 4809 ∧ uu 14 .b = 6295 ∧ uu 14 .c = 7725 ∧ uu 14 .d = 8979 ∧ uu 14 .e = 11611 ∧ ll 14 .O = 9215 ∧ ll 14 .a = 17042 ∧ ll 14 .b = 22208 ∧ ll 14 .c = 27245 ∧ ll 14 .d = 31809 ∧ ll 14 .e = 41122 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e13
    exact ⟨(uuO 13).trans (by rw [q1]),
      (uua 13).trans (by rw [q0, q2]; norm_num),
      (uub 13).trans (by rw [q0, q4]; norm_num),
      (uuc 13).trans (by rw [q0, q5]; norm_num),
      (uud 13).trans (by rw [q0, q2, q3]; norm_num),
      (uue 13).trans (by rw [q0, q2]; norm_num),
      (llO 13).trans (by rw [q7]),
      (lla 13).trans (by rw [q6, q8]; norm_num),
      (llb 13).trans (by rw [q6, q10]; norm_num),
      (llc 13).trans (by rw [q6, q11]; norm_num),
      (lld 13).trans (by rw [q6, q8, q9]; norm_num),
      (lle 13).trans (by rw [q6, q8]; norm_num)⟩
  have e15 : uu 15 .O = 4809 ∧ uu 15 .a = 8914 ∧ uu 15 .b = 11598 ∧ uu 15 .c = 14230 ∧ uu 15 .d = 16639 ∧ uu 15 .e = 21504 ∧ ll 15 .O = 17042 ∧ ll 15 .a = 31423 ∧ ll 15 .b = 41024 ∧ ll 15 .c = 50337 ∧ ll 15 .d = 58668 ∧ ll 15 .e = 75839 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e14
    exact ⟨(uuO 14).trans (by rw [q1]),
      (uua 14).trans (by rw [q0, q2]; norm_num),
      (uub 14).trans (by rw [q0, q4]; norm_num),
      (uuc 14).trans (by rw [q0, q5]; norm_num),
      (uud 14).trans (by rw [q0, q2, q3]; norm_num),
      (uue 14).trans (by rw [q0, q2]; norm_num),
      (llO 14).trans (by rw [q7]),
      (lla 14).trans (by rw [q6, q8]; norm_num),
      (llb 14).trans (by rw [q6, q10]; norm_num),
      (llc 14).trans (by rw [q6, q11]; norm_num),
      (lld 14).trans (by rw [q6, q8, q9]; norm_num),
      (lle 14).trans (by rw [q6, q8]; norm_num)⟩
  have e16 : uu 16 .O = 8914 ∧ uu 16 .a = 16407 ∧ uu 16 .b = 21448 ∧ uu 16 .c = 26313 ∧ uu 16 .d = 30637 ∧ uu 16 .e = 39603 ∧ ll 16 .O = 31423 ∧ ll 16 .a = 58066 ∧ ll 16 .b = 75710 ∧ ll 16 .c = 92881 ∧ ll 16 .d = 108403 ∧ ll 16 .e = 140114 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e15
    exact ⟨(uuO 15).trans (by rw [q1]),
      (uua 15).trans (by rw [q0, q2]; norm_num),
      (uub 15).trans (by rw [q0, q4]; norm_num),
      (uuc 15).trans (by rw [q0, q5]; norm_num),
      (uud 15).trans (by rw [q0, q2, q3]; norm_num),
      (uue 15).trans (by rw [q0, q2]; norm_num),
      (llO 15).trans (by rw [q7]),
      (lla 15).trans (by rw [q6, q8]; norm_num),
      (llb 15).trans (by rw [q6, q10]; norm_num),
      (llc 15).trans (by rw [q6, q11]; norm_num),
      (lld 15).trans (by rw [q6, q8, q9]; norm_num),
      (lle 15).trans (by rw [q6, q8]; norm_num)⟩
  have e17 : uu 17 .O = 16407 ∧ uu 17 .a = 30362 ∧ uu 17 .b = 39551 ∧ uu 17 .c = 48517 ∧ uu 17 .d = 56675 ∧ uu 17 .e = 73258 ∧ ll 17 .O = 58066 ∧ ll 17 .a = 107133 ∧ ll 17 .b = 139826 ∧ ll 17 .c = 171537 ∧ ll 17 .d = 200014 ∧ ll 17 .e = 258553 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e16
    exact ⟨(uuO 16).trans (by rw [q1]),
      (uua 16).trans (by rw [q0, q2]; norm_num),
      (uub 16).trans (by rw [q0, q4]; norm_num),
      (uuc 16).trans (by rw [q0, q5]; norm_num),
      (uud 16).trans (by rw [q0, q2, q3]; norm_num),
      (uue 16).trans (by rw [q0, q2]; norm_num),
      (llO 16).trans (by rw [q7]),
      (lla 16).trans (by rw [q6, q8]; norm_num),
      (llb 16).trans (by rw [q6, q10]; norm_num),
      (llc 16).trans (by rw [q6, q11]; norm_num),
      (lld 16).trans (by rw [q6, q8, q9]; norm_num),
      (lle 16).trans (by rw [q6, q8]; norm_num)⟩
  have e18 : uu 18 .O = 30362 ∧ uu 18 .a = 55958 ∧ uu 18 .b = 73082 ∧ uu 18 .c = 89665 ∧ uu 18 .d = 104475 ∧ uu 18 .e = 135060 ∧ ll 18 .O = 107133 ∧ ll 18 .a = 197892 ∧ ll 18 .b = 258080 ∧ ll 18 .c = 316619 ∧ ll 18 .d = 369429 ∧ ll 18 .e = 477544 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e17
    exact ⟨(uuO 17).trans (by rw [q1]),
      (uua 17).trans (by rw [q0, q2]; norm_num),
      (uub 17).trans (by rw [q0, q4]; norm_num),
      (uuc 17).trans (by rw [q0, q5]; norm_num),
      (uud 17).trans (by rw [q0, q2, q3]; norm_num),
      (uue 17).trans (by rw [q0, q2]; norm_num),
      (llO 17).trans (by rw [q7]),
      (lla 17).trans (by rw [q6, q8]; norm_num),
      (llb 17).trans (by rw [q6, q10]; norm_num),
      (llc 17).trans (by rw [q6, q11]; norm_num),
      (lld 17).trans (by rw [q6, q8, q9]; norm_num),
      (lle 17).trans (by rw [q6, q8]; norm_num)⟩
  have e19 : uu 19 .O = 55958 ∧ uu 19 .a = 103444 ∧ uu 19 .b = 134837 ∧ uu 19 .c = 165422 ∧ uu 19 .d = 193109 ∧ uu 19 .e = 249608 ∧ ll 19 .O = 197892 ∧ ll 19 .a = 365213 ∧ ll 19 .b = 476562 ∧ ll 19 .c = 584677 ∧ ll 19 .d = 681832 ∧ ll 19 .e = 881373 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e18
    exact ⟨(uuO 18).trans (by rw [q1]),
      (uua 18).trans (by rw [q0, q2]; norm_num),
      (uub 18).trans (by rw [q0, q4]; norm_num),
      (uuc 18).trans (by rw [q0, q5]; norm_num),
      (uud 18).trans (by rw [q0, q2, q3]; norm_num),
      (uue 18).trans (by rw [q0, q2]; norm_num),
      (llO 18).trans (by rw [q7]),
      (lla 18).trans (by rw [q6, q8]; norm_num),
      (llb 18).trans (by rw [q6, q10]; norm_num),
      (llc 18).trans (by rw [q6, q11]; norm_num),
      (lld 18).trans (by rw [q6, q8, q9]; norm_num),
      (lle 18).trans (by rw [q6, q8]; norm_num)⟩
  have e20 : uu 20 .O = 103444 ∧ uu 20 .a = 190795 ∧ uu 20 .b = 249067 ∧ uu 20 .c = 305566 ∧ uu 20 .d = 356217 ∧ uu 20 .e = 460469 ∧ ll 20 .O = 365213 ∧ ll 20 .a = 674454 ∧ ll 20 .b = 879724 ∧ ll 20 .c = 1079265 ∧ ll 20 .d = 1259131 ∧ ll 20 .e = 1627578 := by
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := e19
    exact ⟨(uuO 19).trans (by rw [q1]),
      (uua 19).trans (by rw [q0, q2]; norm_num),
      (uub 19).trans (by rw [q0, q4]; norm_num),
      (uuc 19).trans (by rw [q0, q5]; norm_num),
      (uud 19).trans (by rw [q0, q2, q3]; norm_num),
      (uue 19).trans (by rw [q0, q2]; norm_num),
      (llO 19).trans (by rw [q7]),
      (lla 19).trans (by rw [q6, q8]; norm_num),
      (llb 19).trans (by rw [q6, q10]; norm_num),
      (llc 19).trans (by rw [q6, q11]; norm_num),
      (lld 19).trans (by rw [q6, q8, q9]; norm_num),
      (lle 19).trans (by rw [q6, q8]; norm_num)⟩
  exact e20


lemma lowU (n : ℕ) : 5 * (1.8:ℝ) ^ n ≤ 22 * uu n .O ∧ 9 * (1.8:ℝ) ^ n ≤ 22 * uu n .a ∧
    12 * (1.8:ℝ) ^ n ≤ 22 * uu n .b ∧ 15 * (1.8:ℝ) ^ n ≤ 22 * uu n .c ∧
    17 * (1.8:ℝ) ^ n ≤ 22 * uu n .d ∧ 22 * (1.8:ℝ) ^ n ≤ 22 * uu n .e := by
  induction n with
  | zero => simp only [uu, P]; norm_num
  | succ n ih =>
    simp only [uuO, uua, uub, uuc, uud, uue, pow_succ]
    have : 0 < (1.8:ℝ) ^ n := by positivity
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma lowU' (n : ℕ) (x : X) : (5 / 22) * (1.8:ℝ) ^ n ≤ uu n x := by
  have : 0 < (1.8:ℝ) ^ n := by positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lowU n
  cases x <;> linarith

lemma uu_pos (n : ℕ) (x : X) : 0 < uu n x := lt_of_lt_of_le (by positivity) (lowU' n x)

noncomputable def rr (n : ℕ) (x : X) : ℝ := ll n x / uu n x

lemma window (n : ℕ) (hn : 20 ≤ n) : ∀ x, 3.53 * uu n x ≤ ll n x ∧ ll n x ≤ 3.539 * uu n x := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11⟩ := val20
    intro x
    cases x <;> simp only [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11] <;> norm_num
  | succ n _ ih =>
    have h1 := ih .O
    have h2 := ih .a
    have h3 := ih .b
    have h4 := ih .c
    have h5 := ih .d
    have h6 := ih .e
    intro x
    cases x <;> simp only [uuO, uua, uub, uuc, uud, uue, llO, lla, llb, llc, lld, lle] <;>
      constructor <;> linarith

lemma r_diff (n : ℕ) (x : X) : |rr n .O - rr n x| ≤ 660 * (3.1 / 3.24 : ℝ) ^ n := by
  have h0 := uu_pos n .O
  have h1 := uu_pos n x
  have e : rr n .O - rr n x = (ll n .O * uu n x - ll n x * uu n .O) / (uu n .O * uu n x) := by
    rw [rr, rr, div_sub_div _ _ h0.ne' h1.ne']; ring
  have h31 : 0 < (3.1:ℝ) ^ n := by positivity
  have hN : |ll n .O * uu n x - ll n x * uu n .O| ≤ 33 * 3.1 ^ n := by
    obtain ⟨g1, g2, g3, g4, g5, -⟩ := allD n
    cases x
    · simp only [sub_self, abs_zero]; positivity
    all_goals linarith
  have hD : (25 / 484) * (3.24:ℝ) ^ n ≤ uu n .O * uu n x := by
    have := mul_le_mul (lowU' n .O) (lowU' n x) (by positivity) h0.le
    calc (25 / 484) * (3.24:ℝ) ^ n = (5 / 22) * (1.8:ℝ) ^ n * ((5 / 22) * (1.8:ℝ) ^ n) := by
          rw [show (3.24:ℝ) = 1.8 * 1.8 by norm_num, mul_pow]; ring
      _ ≤ _ := this
  rw [e, abs_div, abs_of_pos (mul_pos h0 h1), div_le_iff₀ (mul_pos h0 h1), div_pow]
  have h324 : 0 < (3.24:ℝ) ^ n := by positivity
  calc _ ≤ 33 * (3.1:ℝ) ^ n := hN
    _ ≤ 660 * (3.1 ^ n / 3.24 ^ n) * ((25 / 484) * (3.24:ℝ) ^ n) := by
        have : 660 * ((3.1:ℝ) ^ n / 3.24 ^ n) * ((25 / 484) * (3.24:ℝ) ^ n)
          = 660 * (25 / 484) * 3.1 ^ n := by field_simp
        rw [this]; linarith
    _ ≤ _ := by gcongr

lemma lim_r : ∃ m : ℝ, 3.53 ≤ m ∧ m ≤ 3.539 ∧ ∀ x, Tendsto (fun n => rr n x) atTop (𝓝 m) := by
  have hc : CauchySeq (fun n => rr n .O) := by
    apply cauchySeq_of_le_geometric (3.1 / 3.24 : ℝ) 660 (by norm_num)
    intro n
    have : rr (n + 1) .O = rr n .a := by rw [rr, rr, uuO, llO]
    rw [Real.dist_eq, this]
    exact r_diff n .a
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨m, ge_of_tendsto hm ?_, le_of_tendsto hm ?_, fun x => ?_⟩
  · filter_upwards [eventually_ge_atTop 20] with n hn
    rw [rr, le_div_iff₀ (uu_pos _ _)]; exact (window n hn _).1
  · filter_upwards [eventually_ge_atTop 20] with n hn
    rw [rr, div_le_iff₀ (uu_pos _ _)]; exact (window n hn _).2
  · have h0 : Tendsto (fun n : ℕ => 660 * (3.1 / 3.24 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3.1 / 3.24 : ℝ))
        (by norm_num) (by norm_num)).const_mul 660
    have h1 := squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact r_diff n x) h0
    simpa using hm.sub h1

/-! ### prefixes -/

noncomputable def F (m : ℝ) (w : List X) : ℝ := (dec w).length - m * w.length

lemma F_append (m : ℝ) (u v : List X) : F m (u ++ v) = F m u + F m v := by
  simp only [F, dec_append, List.length_append, Nat.cast_add]; ring

lemma F_triv (m : ℝ) (h0 : 0 ≤ m) (h8 : m ≤ 8) (w : List X) : |F m w| ≤ 8 * w.length := by
  have h1 : ((dec w).length : ℝ) ≤ 8 * w.length := by exact_mod_cast (len_dec w).2
  have h2 : (0:ℝ) ≤ (dec w).length := by positivity
  have h3 : (0:ℝ) ≤ w.length := by positivity
  have h4 := mul_le_mul_of_nonneg_right h8 h3
  have h5 := mul_nonneg h0 h3
  rw [abs_le, F]; constructor <;> linarith

lemma F_blocks (m ε : ℝ) (h0 : 0 ≤ m) (h8 : m ≤ 8) (hε : 0 ≤ ε) (f : X → List X) (B : ℕ)
    (h1 : ∀ x, |F m (f x)| ≤ ε * (f x).length) (h2 : ∀ x, (f x).length ≤ B) :
    ∀ (w : List X) (k : ℕ), |F m ((w.flatMap f).take k)| ≤ ε * k + 8 * B := by
  intro w
  induction w with
  | nil => intro k; simp [F]; positivity
  | cons x w ih =>
    intro k
    rw [List.flatMap_cons, List.take_append]
    rcases le_total k (f x).length with h | h
    · rw [Nat.sub_eq_zero_of_le h, List.take_zero, List.append_nil]
      have e1 := F_triv m h0 h8 ((f x).take k)
      have e2 : (((f x).take k).length : ℝ) ≤ B := by
        have := h2 x
        have : ((f x).take k).length ≤ B := by rw [List.length_take]; omega
        exact_mod_cast this
      have : 0 ≤ ε * k := by positivity
      linarith
    · rw [List.take_of_length_le h, F_append]
      have e1 := abs_add_le (F m (f x)) (F m ((w.flatMap f).take (k - (f x).length)))
      have e2 := ih (k - (f x).length)
      rw [Nat.cast_sub h] at e2
      have := h1 x
      linarith

lemma len_P (n : ℕ) (x : X) : (P n x).length ≤ 4 ^ n := by
  induction n generalizing x with
  | zero => simp [P]
  | succ n ih =>
    have h1 := ih .O
    have h2 := ih .a
    have h3 := ih .b
    have h4 := ih .c
    have h5 := ih .d
    have h6 := ih .e
    rw [pow_succ]
    cases x <;> simp [P, sig] <;> omega

lemma len_flat (n : ℕ) (w : List X) : w.length ≤ (w.flatMap (P n)).length := by
  induction n with
  | zero => simp [P]
  | succ n ih => rw [← Sub_flat]; exact ih.trans (len_Sub _)

lemma a_bound {m : ℝ} (h0 : 0 ≤ m) (h8 : m ≤ 8)
    (hm : ∀ x, Tendsto (fun n => rr n x) atTop (𝓝 m)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ k : ℕ, |((a (k + 1) : ℕ) : ℝ) - m * (k + 1)| ≤ ε * k + C := by
  have h1 : ∀ x, ∀ᶠ n in atTop, |rr n x - m| ≤ ε := fun x => by
    have := (Metric.tendsto_nhds.1 (hm x)) ε hε
    filter_upwards [this] with n hn
    rw [Real.dist_eq] at hn; exact hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h1 .O).and ((h1 .a).and ((h1 .b).and ((h1 .c).and
    ((h1 .d).and (h1 .e))))))
  have h2 : ∀ x, |F m (P (2 * N) x)| ≤ ε * (P (2 * N) x).length := by
    intro x
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hN (2 * N) (by omega)
    have hx : |rr (2 * N) x - m| ≤ ε := by cases x <;> assumption
    have hp := uu_pos (2 * N) x
    have e : F m (P (2 * N) x) = (rr (2 * N) x - m) * uu (2 * N) x := by
      rw [sub_mul, rr, div_mul_cancel₀ _ hp.ne']; rfl
    rw [e, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right hx hp.le
  obtain ⟨u, hu⟩ := T_split N
  refine ⟨8 * u.length + 8 * ((4 ^ (2 * N) : ℕ) : ℝ) + 1 + m, fun k => ?_⟩
  obtain ⟨v, hv⟩ := hu (k + 1)
  have hl := (len_T (k + 1)).trans (len_flat (2 * N) (T (k + 1)))
  have hk : k < (T (k + 1 + N)).length := lt_of_lt_of_le (by omega) (len_T (k + 1 + N))
  rw [a_eq _ k hk]
  have hkl : (((T (k + 1 + N)).take k).length : ℝ) = k := by
    rw [List.length_take, min_eq_left hk.le]
  have key : |F m ((T (k + 1 + N)).take k)| ≤ 8 * u.length + (ε * k + 8 * ((4 ^ (2 * N) : ℕ) : ℝ)) := by
    rw [hv, List.take_append, F_append, List.take_append_of_le_length (by omega)]
    have e1 := F_triv m h0 h8 (u.take k)
    have e2 := F_blocks m ε h0 h8 hε.le (P (2 * N)) _ h2 (len_P (2 * N)) (T (k + 1)) (k - u.length)
    have e3 : ((u.take k).length : ℝ) ≤ u.length := by
      have : (u.take k).length ≤ u.length := by rw [List.length_take]; omega
      exact_mod_cast this
    have e4 : ((k - u.length : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
    have e5 := mul_le_mul_of_nonneg_left e4 hε.le
    have e6 := abs_add_le (F m (u.take k))
      (F m (((T (k + 1)).flatMap (P (2 * N))).take (k - u.length)))
    linarith
  rw [F, hkl] at key
  push_cast at key ⊢
  rw [abs_le] at key ⊢
  constructor <;> linarith [key.1, key.2]

lemma cap_sub (w : List X) : ∀ k, 2 * (dec ((Sub w ++ [X.O]).take k)).length ≤ 9 * k := by
  induction w with
  | nil => intro k; rcases k with _ | k <;> simp [dl]; omega
  | cons x w ih =>
    intro k
    cases x
    · rcases k with _ | k
      · simp
      · have := ih k
        simp [sig, dl] at this ⊢; omega
    · rcases k with _ | _ | k
      · simp
      · simp [sig, dl]
      · have := ih k
        simp [sig, dl] at this ⊢; omega
    · rcases k with _ | _ | k
      · simp
      · simp [sig, dl]
      · have := ih k
        simp [sig, dl] at this ⊢; omega
    · rcases k with _ | _ | k
      · simp
      · simp [sig, dl]
      · have := ih k
        simp [sig, dl] at this ⊢; omega
    · rcases k with _ | _ | _ | k
      · simp
      · simp [sig, dl]
      · simp [sig, dl]
      · have := ih k
        simp [sig, dl] at this ⊢; omega
    · rcases k with _ | _ | _ | _ | k
      · simp
      · simp [sig, dl]
      · simp [sig, dl]
      · simp [sig, dl]
      · have := ih k
        simp [sig, dl] at this ⊢; omega

lemma a_cap (k : ℕ) : 2 * a (k + 1) ≤ 9 * (k + 1) := by
  rw [a_eq (k + 1) k (lt_of_lt_of_le (by omega) (len_T (k + 1))), T_eq]
  rcases k with _ | k
  · simp
  · have := cap_sub (Sub (T (k + 1)) ++ [.O]) k
    simp only [List.take_succ_cons, dec_cons, List.length_append, dl, List.length_cons,
      List.length_nil]
    omega

end OMA_Aux_288928

open Filter Topology OMA.S_oeis_a288928_c2 OMA_Aux_288928 in
theorem OMA.solution : type_of% @OMA.S_oeis_a288928_c2.main := by
  obtain ⟨m, hm1, hm2, hm⟩ := lim_r
  have h0 : 0 ≤ m := by linarith
  have h8 : m ≤ 8 := by linarith
  refine ⟨m, ⟨hm1, by linarith⟩, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨C, hC⟩ := a_bound h0 h8 hm (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * |C| / ε)
    refine ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have h1 := hC k
    have hk : (N : ℝ) ≤ k := by exact_mod_cast (by omega : N ≤ k)
    have hp : (0:ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have e : ((a (k + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - m
        = (((a (k + 1) : ℕ) : ℝ) - m * (k + 1)) / ((k + 1 : ℕ) : ℝ) := by
      rw [sub_div]; push_cast
      rw [mul_div_assoc, div_self (by positivity), mul_one]
    rw [Real.dist_eq, e, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    have h2 : 2 * |C| < N * ε := (div_lt_iff₀ hε).1 hN
    have h3 := mul_le_mul_of_nonneg_right hk hε.le
    have h4 := le_abs_self C
    push_cast
    nlinarith
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hp : (0:ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 : 2 * ((a (k + 1) : ℕ) : ℝ) ≤ 9 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast a_cap k
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ ((a (k + 1) : ℕ) : ℝ) := by
      have hl := lt_of_lt_of_le (Nat.lt_succ_self k) (len_T (k + 1))
      have := (len_dec ((T (k + 1)).take k)).1
      rw [List.length_take, min_eq_left hl.le] at this
      rw [a_eq (k + 1) k hl]
      exact_mod_cast Nat.succ_le_succ this
    have h3 : ((a (k + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 9 / 2 := by
      rw [div_le_iff₀ hp]; linarith
    have h4 : 1 ≤ ((a (k + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hp]; linarith
    constructor <;> linarith
