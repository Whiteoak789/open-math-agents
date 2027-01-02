import OMAReductions.R_oeis_a350545_R1_H1_R1_H2_R2

-- Reduction oeis-a350545.R1.H1.R1.H2.R2.H2.R1 of step oeis-a350545.R1.H1.R1.H2.R2.H2
-- Credit: @MonMothma1ABY

/-!
# Large outer digits force an exponentially large radicand

In the large outer digit family the remainder is at least 4 (parity, and r = 2
would give the period-two radicand t*t+2), and 2*s*u + 2*b = r*F gives s ≥ 2t.
Hence k ≥ 4(m+1)^2 + 4 ≥ 2u + 4, where u ≥ F(p-2) is the top-left entry of the core.
So any radicand of period p below 2F(p-2) is a competitor. For p = 13 the
radicand 193 = 13^2 + 24 is used directly, since there u ≥ 89 gives k ≥ 200.
The remaining growth bound is split into the finite range p ≤ 2017 and the
asymptotic range p > 2017. Numerically the least radicand of period p stays
near p^2, far below 2F(p-2).
The word, matrix and period lemmas used here are from the parent reduction
oeis-a350545.R1.H1.R1.H2.R2 by @GTXFerrari.
-/

namespace OMA.R_oeis_a350545_R1_H1_R1_H2_R2_H2_R1

open OMA.S_oeis_a350545
open OMA.R_oeis_a350545_R1_H1_R1_H2_R2

/-- The top-left entry of a positive word grows at least like the Fibonacci numbers. -/
lemma fib_top {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) :
    ∃ A B C D : ℕ, (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![A,B; C,D] ∧
      Nat.fib (l.length + 1) ≤ A ∧ Nat.fib l.length ≤ C := by
  induction l with
  | nil =>
    refine ⟨1,0,0,1,?_,by simp,by simp⟩
    simp only [List.map_nil,List.prod_nil]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  | cons t l ih =>
    obtain ⟨A,B,C,D,h,hA,hC⟩ := ih (fun x hx => hl x (by simp [hx]))
    have ht := hl t (by simp)
    refine ⟨t*A+C,t*B+D,A,B,cons_matrix t h,?_,?_⟩
    · have e : Nat.fib (l.length + 1 + 1) = Nat.fib l.length + Nat.fib (l.length + 1) :=
        Nat.fib_add_two
      have : A ≤ t*A := Nat.le_mul_of_pos_left A ht
      simp only [List.length_cons]
      omega
    · simpa using hA

lemma core_fib {l : List ℕ} {u v w : ℕ} (hl : ∀ x ∈ l, 0 < x)
    (mat : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; v,w]) :
    Nat.fib (l.length + 1) ≤ u := by
  obtain ⟨A,B,C,D,h,hA,_⟩ := fib_top hl
  obtain ⟨e,-,-,-⟩ := entries (h.symm.trans mat)
  omega

/-- The expansion of the square root of t*t+2 has period two. -/
lemma period_two (t : ℕ) (ht : 0 < t) : period (t*t+2) = 2 := by
  apply (word_iff Nat.prime_two (le_refl 2) (by omega)).mpr
  refine ⟨[t], rfl, by simpa using ht, t, 1, 0, ?_, by ring⟩
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]

/-- For an admissible pair the remainder is at least 4 and the integer part is at
least twice the outer digit, provided 2b < u. -/
lemma config_bound {l : List ℕ} {p t u v w b r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (len : l.length+3 = p) (pos : ∀ x ∈ l, 0 < x)
    (mat : (l.map fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![u,v; v,w])
    (ht : 0 < t) (hv : 0 < v) (hvu : v < u) (det : u*w = v*v+1)
    (par : Even (u*(t*u+v))) (hr : 2 ≤ r) (hbu : 2*b < u)
    (eq : r+2*b*(t*u+v) = u*u) :
    ∃ a : ℕ, 2*a + 2*b*((t*u+v)*t+(t*v+w)) = u*(t*u+v) ∧ 4 ≤ r ∧ 2*t ≤ a := by
  obtain ⟨a,ea,_,per,_⟩ := lift_pair hp len pos mat ht hv det par hr eq
  have hA := outer_det det t
  have key : 2*(a*u) + 2*b = r*t*u + r*v := by
    linear_combination u*ea - 2*b*hA - (t*u+v)*eq
  have r4 : 4 ≤ r := by
    rcases Nat.even_or_odd u with ⟨c,hc⟩|⟨c,hc⟩
    · have hu2 : u*u = 4*(c*c) := by rw [hc]; ring
      have hX : 2*b*(t*u+v) = 2*(b*(t*u+v)) := by ring
      by_contra h
      have r2 : r = 2 := by omega
      subst r2
      have e2 : 2*(a*u + b) = 2*(t*u + v) := by linear_combination key
      have hat : a = t := by
        rcases lt_trichotomy a t with h'|h'|h'
        · have h3 : a*u + u ≤ t*u :=
            calc a*u + u = (a+1)*u := by ring
              _ ≤ t*u := Nat.mul_le_mul_right u h'
          omega
        · exact h'
        · have h3 : t*u + u ≤ a*u :=
            calc t*u + u = (t+1)*u := by ring
              _ ≤ a*u := Nat.mul_le_mul_right u h'
          omega
      rw [hat] at per
      have := period_two t ht
      omega
    · have hF : Even (t*u+v) := by
        rcases Nat.even_mul.mp par with h|h
        · exact absurd h (Nat.not_even_iff_odd.mpr ⟨c,hc⟩)
        · exact h
      obtain ⟨f,hf⟩ := hF
      have hu2 : u*u = 4*(c*c+c)+1 := by rw [hc]; ring
      have hX : 2*b*(t*u+v) = 4*(b*f) := by rw [hf]; ring
      omega
  refine ⟨a,ea,r4,?_⟩
  by_contra h
  have h0 : a < 2*t := Nat.lt_of_not_le h
  have h4 : 4*t ≤ r*t := Nat.mul_le_mul_right t r4
  have h1 : 2*a + 1 ≤ r*t := by omega
  have h3 : 2*(a*u) + u ≤ r*t*u :=
    calc 2*(a*u) + u = (2*a+1)*u := by ring
      _ ≤ r*t*u := Nat.mul_le_mul_right u h1
  omega

theorem nth_six : Nat.nth Nat.Prime 6 = 17 := by
  have h : Nat.count Nat.Prime 17 = 6 := by decide
  rw [← h]
  exact Nat.nth_count (by decide)

/-- The period-13 word of 193 = 13^2 + 24. -/
lemma word193 : (([1,8,3,2,1,3,3,1,2,3,8,1] : List ℕ).map
    fun a => (!![a,1; 1,0] : Matrix (Fin 2) (Fin 2) ℕ)).prod = !![126985,113327; 113327,101138] := by
  simp

/-- Finite range: every prime period 17 ≤ p ≤ 2017 occurs below 2F(p-2). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 17 ≤ p → p ≤ 2017 →
    ∃ j : ℕ, ¬ IsSquare j ∧ OMA.S_oeis_a350545.period j = p ∧ j < 2 * Nat.fib (p - 2)

/-- Asymptotic range: every prime period p > 2017 occurs below 2F(p-2). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 2017 < p →
    ∃ j : ℕ, ¬ IsSquare j ∧ OMA.S_oeis_a350545.period j = p ∧ j < 2 * Nat.fib (p - 2)

theorem main : H1 → H2 → OMA.R_oeis_a350545_R1_H1_R1_H2_R2.H2 := by
  intro hG1 hG2 n hn ne p l u v w len rev bd mat hu hv hvu hw det m b hb hbm T t mt F A r s k
    par hr hrF endpt even ns lim
  have hp : p.Prime := Nat.prime_nth_prime _
  have big : 13 ≤ p := large_prime hn
  have pos : ∀ x ∈ l, 0 < x := fun x h => (bd x h).1
  have hmm : m*m ≤ (u-1)/2 := Nat.sqrt_le _
  have hm1 : (u-1)/2 < (m+1)*(m+1) := Nat.lt_succ_sqrt _
  have hbb : b*b ≤ m*m := Nat.mul_le_mul hbm hbm
  have hbu : 2*b < u := by have := Nat.le_mul_self b; omega
  have ht : 0 < t := by omega
  have hR : r+2*b*(t*u+v) = u*u := by unfold r F at hr ⊢; omega
  obtain ⟨a,ea,r4,ta⟩ := config_bound hp (by omega) len pos mat ht hv hvu det par hr hbu hR
  have sa : s = a := by
    change (u*(t*u+v)-2*b*((t*u+v)*t+(t*v+w)))/2 = a
    rw [← ea]
    omega
  have ka : k = a*a+r := by unfold k; rw [sa]
  have hfib := core_fib pos mat
  have sq := Nat.mul_le_mul ta ta
  have tm : m+1 ≤ t := mt
  have sq2 := Nat.mul_le_mul tm tm
  have e4 : 2*t*(2*t) = 4*(t*t) := by ring
  have kb : 2*u+4 ≤ k := by
    rw [ka]
    omega
  by_cases h6 : n = 6
  · have p13 : p = 13 := by
      show Nat.nth Nat.Prime (n-1) = 13
      rw [h6]
      exact nth_five
    have hl : l.length = 10 := by omega
    rw [hl] at hfib
    have f11 : Nat.fib (10+1) = 89 := by decide
    have m6 : 6 ≤ m := Nat.le_sqrt.mpr (by omega)
    have k200 : 200 ≤ k := by
      rw [ka]
      have a14 : 14 ≤ a := by omega
      have := Nat.mul_le_mul a14 a14
      omega
    refine ⟨13, 24, [1,8,3,2,1,3,3,1,2,3,8,1], 126985, 113327, 101138,
      by omega, by norm_num, by norm_num, by simp [p13], rfl, by decide, word193, by norm_num⟩
  · have p17 : 17 ≤ p := by
      rw [← nth_six]
      exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
    obtain ⟨j,nj,pj,jlt⟩ : ∃ j : ℕ, ¬ IsSquare j ∧ period j = p ∧ j < 2 * Nat.fib (p - 2) := by
      rcases le_or_gt p 2017 with h|h
      · exact hG1 p hp p17 h
      · exact hG2 p hp h
    have hl : l.length + 1 = p - 2 := by omega
    rw [hl] at hfib
    exact (competitor hp big).mp ⟨j, by omega, nj, pj⟩

end OMA.R_oeis_a350545_R1_H1_R1_H2_R2_H2_R1
