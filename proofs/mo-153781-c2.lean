import OMAStatements.S_mo_153781_c2
-- Problem: mo-153781-c2
-- Upstream: open-math-agents statements/mo-153781-c2.lean (declaration OMA.S_mo_153781_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Parts 1-2: the first components always agree; the second-component difference of the two sides is -δ²f(x₁,y₁,z₁) (resp. f - g - δ¹h at (x₁,y₁)) by noncomm_ring, so the identity holds for all inputs iff the cochain condition holds (specialise to (a,0),(b,0),(c,0)). Part 3: with f biadditive and δ²f = 0 (so f(ab,c) = a f(b,c) + f(a,bc) - f(a,b)c), the ε² difference is obs f(x₁,y₁,z₁) - δ²g(x₁,y₁,z₁) after expanding by additivity and the cocycle identity at (x₁,y₁,z₂),(x₁,y₂,z₁),(x₂,y₁,z₁). Part 4: expand δ³(obs f) and rewrite f(f(ab,c),d), f(a,f(bc,d)), f(a·f(b,c),d), f(f(a,b)c,d), f(ab,f(c,d)) with the cocycle identity; everything cancels (noncomm_ring).
-/
namespace OMA.S_mo_153781_c2

theorem sol_aux :
    ∀ (A : Type*) [Ring A] (f g : A → A → A) (h : A → A),
      ((∀ x y z : A × A, starMul f (starMul f x y) z = starMul f x (starMul f y z)) ↔
        ∀ a b c : A, coboundary2 f a b c = 0) ∧
      ((∀ x y : A × A, gaugeMap h (starMul f x y) = starMul g (gaugeMap h x) (gaugeMap h y)) ↔
        ∀ a b : A, f a b - g a b = coboundary1 h a b) ∧
      ((∀ a b c, f (a + b) c = f a c + f b c) →
       (∀ a b c, f a (b + c) = f a b + f a c) →
       (∀ a b c, coboundary2 f a b c = 0) →
        ((∀ x y z : A × A × A,
            starMul2 f g (starMul2 f g x y) z = starMul2 f g x (starMul2 f g y z)) ↔
          ∀ a b c : A, obs f a b c = coboundary2 g a b c) ∧
        (∀ a b c d : A, coboundary3 (obs f) a b c d = 0)) := by
  intro A _ f g h
  refine ⟨?_, ?_, ?_⟩
  · have key : ∀ x y z : A × A, (starMul f (starMul f x y) z).2 - (starMul f x (starMul f y z)).2 =
        -coboundary2 f x.1 y.1 z.1 := by
      intro x y z; simp only [starMul, coboundary2]; noncomm_ring
    constructor
    · intro H a b c
      have := key (a, 0) (b, 0) (c, 0)
      rw [H, sub_self] at this
      exact neg_eq_zero.mp this.symm
    · intro H x y z
      refine Prod.ext (by simp only [starMul, mul_assoc]) ?_
      have := key x y z
      rw [H, neg_zero] at this
      exact sub_eq_zero.mp this
  · have key : ∀ x y : A × A, (gaugeMap h (starMul f x y)).2 -
        (starMul g (gaugeMap h x) (gaugeMap h y)).2 = f x.1 y.1 - g x.1 y.1 - coboundary1 h x.1 y.1 := by
      intro x y; simp only [gaugeMap, starMul, coboundary1]; noncomm_ring
    constructor
    · intro H a b
      have := key (a, 0) (b, 0)
      rw [H, sub_self] at this
      exact sub_eq_zero.mp this.symm
    · intro H x y
      refine Prod.ext (by simp only [gaugeMap, starMul]) ?_
      have := key x y
      rw [H, sub_self] at this
      exact sub_eq_zero.mp this
  · intro hL hR H
    have hc : ∀ a b c, f (a * b) c = a * f b c + f a (b * c) - f a b * c := by
      intro a b c
      have := H a b c
      simp only [coboundary2] at this
      rw [← sub_eq_zero, ← neg_eq_zero, ← this]
      abel
    have hsL : ∀ a b c, f (a - b) c = f a c - f b c := by
      intro a b c
      have := hL (a - b) b c
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    have hsR : ∀ a b c, f a (b - c) = f a b - f a c := by
      intro a b c
      have := hR a (b - c) c
      rw [sub_add_cancel] at this
      rw [this, add_sub_cancel_right]
    refine ⟨?_, ?_⟩
    · have key2 : ∀ x y z : A × A × A, (starMul2 f g (starMul2 f g x y) z).2.1 -
          (starMul2 f g x (starMul2 f g y z)).2.1 = -coboundary2 f x.1 y.1 z.1 := by
        intro x y z; simp only [starMul2, coboundary2]; noncomm_ring
      have key3 : ∀ x y z : A × A × A, (starMul2 f g (starMul2 f g x y) z).2.2 -
          (starMul2 f g x (starMul2 f g y z)).2.2 = obs f x.1 y.1 z.1 - coboundary2 g x.1 y.1 z.1 := by
        intro x y z
        simp only [starMul2, hL, hR]
        rw [hc x.1 y.1 z.2.1, hc x.1 y.2.1 z.1, hc x.2.1 y.1 z.1]
        simp only [obs, coboundary2]
        noncomm_ring
      constructor
      · intro Hs a b c
        have := key3 (a, 0, 0) (b, 0, 0) (c, 0, 0)
        rw [Hs, sub_self] at this
        exact sub_eq_zero.mp this.symm
      · intro Hs x y z
        refine Prod.ext (by simp only [starMul2, mul_assoc]) (Prod.ext ?_ ?_)
        · have := key2 x y z
          rw [H, neg_zero] at this
          exact sub_eq_zero.mp this
        · have := key3 x y z
          rw [Hs, sub_self] at this
          exact sub_eq_zero.mp this
    · intro a b c d
      have hA : f (f (a * b) c) d = f (a * f b c) d + f (f a (b * c)) d - f (f a b * c) d := by
        rw [hc a b c, hsL, hL]
      have hC : f a (f (b * c) d) = f a (b * f c d) + f a (f b (c * d)) - f a (f b c * d) := by
        rw [hc b c d, hsR, hR]
      simp only [coboundary3, obs]
      rw [hA, hC, hc a (f b c) d, hc (f a b) c d, hc a b (f c d)]
      noncomm_ring

end OMA.S_mo_153781_c2

theorem OMA.solution : type_of% @OMA.S_mo_153781_c2.main := OMA.S_mo_153781_c2.sol_aux
