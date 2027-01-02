import OMAStatements.S_arxiv_2607_06247_c2

open OMA.S_arxiv_2607_06247_c2

namespace OMA.P_arxiv_2607_06247_c2

theorem pa (x y z : Cat) : plus (plus x y) z = plus x (plus y z) := by
  induction x with
  | e => rfl
  | node a b ia ib => simp [plus, ib]

theorem pe (x : Cat) : plus x .e = x := by
  induction x with
  | e => rfl
  | node a b ia ib => simp [plus, ib]

theorem mn (a b c d : Cat) :
    minus (.node a (.node b c)) d = .node a (minus (.node b c) d) := by
  cases c <;> rfl

theorem ma (x y z : Cat) : minus (minus x y) z = minus x (minus y z) := by
  induction x generalizing y z with
  | e => rfl
  | node a b ia ib =>
    cases b with
    | e => simp [minus, ia]
    | node c d =>
      cases d <;> simp only [mn, minus] at ib ⊢ <;>
        simpa only [mn, minus, Cat.node.injEq, true_and] using ib y z

theorem me (x : Cat) : minus x .e = x := by
  induction x with
  | e => rfl
  | node a b ia ib =>
    cases b with
    | e => simp [minus, ia]
    | node c d => rw [mn, ib]

theorem sm (x y : Cat) : size (minus x y) = size x + size y := by
  induction x with
  | e => simp [minus, size]
  | node a b ia ib =>
    cases b with
    | e => simp [minus, size, ia, Nat.add_assoc]
    | node c d => simp only [mn, size] at ib ⊢; rw [ib]; omega

theorem sp (x y : Cat) : size (plus x y) = size x + size y := by
  induction x with
  | e => simp [plus, size]
  | node a b ia ib => simp [plus, size, ib, Nat.add_assoc]

theorem mg (x y : Cat) : minus (gamma x) y = plus x (lam y) := by
  induction x with
  | e => rfl
  | node a b ia ib =>
    cases b <;> simp only [gamma, plus, lam] at ib ⊢ <;> rw [mn, ib]

theorem sh (x : Cat) : size (h x) = size x := by
  induction x with
  | e => rfl
  | node a b ia ib => simp [h, sm, gamma, sp, lam, size, ia, ib]; omega

theorem hp (x y : Cat) : h (plus x y) = minus (h y) (h x) := by
  induction x with
  | e => simp [plus, h, me]
  | node a b ia ib => simp only [plus, h, ib, ma]

theorem hl (x y : Cat) : h (plus x (lam y)) = plus (h y) (lam (h x)) := by
  rw [hp]
  change minus (gamma (h y)) (h x) = _
  exact mg _ _

theorem rl (x : Cat) : rev (lam x) = lam (rev x) := rfl

theorem rp (x y : Cat) : rev (plus x y) = plus (rev y) (rev x) := by
  induction x with
  | e => simp [plus, rev, pe]
  | node a b ia ib => simp [plus, rev, ib, pa]

theorem rr (x : Cat) : rev (rev x) = x := by
  induction x with
  | e => rfl
  | node a b ia ib => simp [rev, rp, rl, ia, ib, lam, plus]

theorem cc (x : Cat) : corev (corev x) = x := by
  induction x with
  | e => rfl
  | node a b ia ib => simp [corev, ia, ib]

theorem hr (x : Cat) : h (rev x) = rev (corev x) := by
  induction x with
  | e => rfl
  | node a b ia ib => simp [rev, hl, corev, ia, ib]

theorem factor (x : Cat) : h x = rev (corev (rev x)) := by
  simpa only [rr] using hr (rev x)

theorem hh (x : Cat) : h (h x) = x := by
  rw [factor (h x), factor x, rr, cc, rr]

theorem hm (x y : Cat) : h (minus x y) = plus (h y) (h x) := by
  simpa only [hh] using (congrArg h (hp (h y) (h x))).symm

theorem snoc (x y u v : Cat) (eq : plus x (lam y) = plus u (lam v)) :
    x = u ∧ y = v := by
  have eq' := congrArg rev eq
  change rev (plus x (lam y)) = rev (plus u (lam v)) at eq'
  rw [rp, rp, rl, rl] at eq'
  simp only [lam, plus, Cat.node.injEq] at eq'
  exact ⟨by simpa only [rr] using congrArg rev eq'.2,
    by simpa only [rr] using congrArg rev eq'.1⟩

theorem fixed (t : Cat) : h t = t ↔ t = .e ∨ ∃ u : Cat, t = plus u (lam (h u)) := by
  constructor
  · intro eq
    cases ht : rev t with
    | e => exact Or.inl (by simpa only [rr, rev] using congrArg rev ht)
    | node a b =>
      have hs : t = plus (rev b) (lam (rev a)) := by
        simpa only [rr, rev] using congrArg rev ht
      rw [hs, hl] at eq
      exact Or.inr ⟨rev b, by rw [hs, (snoc _ _ _ _ eq).2]⟩
  · rintro (rfl | ⟨u, rfl⟩)
    · rfl
    · rw [hl, hh]

theorem odd_fixed (t : Cat) (ht : h t = t) (hne : t ≠ .e) : Odd (size t) := by
  obtain ⟨u, rfl⟩ := (fixed t).1 ht |>.resolve_left hne
  refine ⟨size u, ?_⟩
  simp only [sp, lam, size, sh]
  omega

theorem rm (x y : Cat) : rpath (minus x y) = rpath x + rpath y := by
  induction x with
  | e => simp [minus, rpath]
  | node a b ia ib =>
    cases b with
    | e => simp [minus, rpath, ia, Nat.add_assoc]
    | node c d => cases d <;> simp only [mn, minus, rpath] at ib ⊢ <;> exact ib

theorem rgamma (x : Cat) : rpath (gamma x) = 1 := by
  induction x with
  | e => rfl
  | node a b ia ib => cases b <;> simpa only [gamma, plus, lam, rpath] using ib

theorem rh (x : Cat) : rpath (h x) = subtrees x := by
  induction x with
  | e => rfl
  | node a b ia ib => simp [h, rm, rgamma, ib, subtrees, Nat.add_comm]

theorem im (x y : Cat) : internal (minus x y) = internal x + internal y := by
  induction x with
  | e => simp [minus, internal]
  | node a b ia ib =>
    cases b with
    | e => simp [minus, internal, ia, Nat.add_assoc]
    | node c d => cases d <;> simp only [mn, minus, internal] at ib ⊢ <;> omega

theorem ig (x : Cat) (hx : x ≠ .e) : internal (gamma x) = internal x := by
  induction x with
  | e => exact (hx rfl).elim
  | node a b ia ib =>
    cases b with
    | e => simp [gamma, plus, lam, internal, Nat.add_comm]
    | node c d =>
      have eq := ib (by simp)
      simp only [gamma, plus, lam, internal] at eq ⊢
      rw [eq]

theorem ihl (x : Cat) : x ≠ .e → internal (h x) = leaves x := by
  have hn (t : Cat) : t ≠ .e → h t ≠ .e := by
    intro ht eq
    apply ht
    simpa only [hh, h] using congrArg h eq
  induction x with
  | e => simp
  | node a b ia ib =>
    intro _
    rw [h, im]
    cases a <;> cases b <;>
      simp [show h .e = .e from rfl, show internal (gamma .e) = 1 from rfl,
        leaves, internal, ig, hn, ia, ib, Nat.add_comm]

end OMA.P_arxiv_2607_06247_c2

open OMA.P_arxiv_2607_06247_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06247_c2.main := by
  have hn (t : Cat) (ht : t ≠ .e) : h t ≠ .e := by
    intro eq
    apply ht
    simpa only [hh, h] using congrArg h eq
  exact ⟨⟨ma, fun x => ⟨me x, rfl⟩, sm⟩, ⟨sh, hh, fun x y => ⟨hp x y, hm x y⟩, hl⟩,
    ⟨fixed, fun x y eq => (snoc _ _ _ _ eq).1, odd_fixed⟩,
    ⟨fun x => ⟨rh x, by simpa only [hh] using (rh (h x)).symm⟩,
      fun x hx => ⟨by simpa only [hh] using (ihl (h x) (hn x hx)).symm, ihl x hx⟩⟩,
    ⟨fun x => ⟨rr x, cc x⟩, factor, fun x => by simp only [donagheyM, rr, hh]⟩⟩
