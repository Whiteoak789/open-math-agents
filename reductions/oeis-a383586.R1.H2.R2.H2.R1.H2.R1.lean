import OMAReductions.R_oeis_a383586_R1_H2_R2_H2_R1

/-!
# Splitting the remaining ten-pour range and closing S >= 147964

The parent step asks for a starting state that cannot be emptied in at most
ten legal pours for every sum S with 17497 <= S < 215164.

Proved here: every sum S >= 147964 admits a starting state (51, 70, A, B) with
A in {q, q+1, q+2, q+3} where q = (S - 121) / 3, avoiding multiples of 51 and
70 for A and ensuring B % 5 != (3 * A) % 5. Tracking the tighter invariant
4q > 11U (with U = 70 * 2^8 at depth 8) together with the balanced-difference
and divisibility conditions rules out all ten-pour solutions for S >= 147964.

Left open (four independent sub-ranges covering 17497 <= S < 147964):
* H1: finite interval 17497 <= S < 53884.
* H2: 53884 <= S < 147964 with S % 3 = 1.
* H3: 53884 <= S < 147964 with S % 3 = 2.
* H4: 53884 <= S < 147964 with S % 3 = 0.
-/

namespace OMA.R_oeis_a383586_R1_H2_R2_H2_R1_H2_R1
open OMA.S_oeis_a383586
open OMA.R_oeis_a383586_R1_H2_R2_H2_R1

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 20000 in
lemma far10_147964 (S : ℕ) (hS : 147964 ≤ S) : ¬ diameterAtMost S 10 := by
  let can2_2v (x y : ℕ) : Bool :=
    let a := min x y
    let b := max x y
    (a == 0) || (a == b) || (2 * a == b) || (3 * a == b)

  let dfs2 : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun x y => !(can2_2v x y))
      (fun _ rec x y =>
        let a := min x y
        let b := max x y
        !(can2_2v a b) && rec (2*a) (b-a) && rec (2*a) b && rec a (2*b))
  have ds0 (x y : ℕ) : dfs2 0 x y = !(can2_2v x y) := rfl
  have ds1 (k x y : ℕ) : dfs2 (k+1) x y =
      (let a := min x y
       let b := max x y
       !(can2_2v a b) && dfs2 k (2*a) (b-a) && dfs2 k (2*a) b && dfs2 k a (2*b)) := rfl
  have dfs2_comm (k x y : ℕ) : dfs2 k x y = dfs2 k y x := by
    cases k <;> simp [ds0, ds1, can2_2v, Nat.min_comm, Nat.max_comm]

  have not_can2_of_pair {x y A B : ℕ}
      (h2v : can2_2v x y = false)
      (hxA : 2 * x ≠ A) (hyA : 2 * y ≠ A)
      (hxB : 3*x < B) (hyB : 3*y < B)
      (hx3 : 3 * x ≠ A) (hy3 : 3 * y ≠ A)
      (hxyA : x + y < A)
      (hAB_gap : x < B - A ∧ y < B - A)
      (hAB_lt : A < B)
      (hB3A : B ≠ 3 * A) :
      ¬ canEmptyWithin 2 ![x, y, A, B] := by
    have h2v' : ¬ (min x y = 0 ∨ min x y = max x y ∨ 2 * min x y = max x y ∨ 3 * min x y = max x y) := by
      simp only [can2_2v, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h2v
      omega
    have hx0 : 0 < x := by omega
    have hy0 : 0 < y := by omega
    have hxy : x ≠ y := by omega
    have h2xy : 2 * x ≠ y := by omega
    have h2yx : 2 * y ≠ x := by omega
    have h3xy : 3 * x ≠ y := by omega
    have h3yx : 3 * y ≠ x := by omega
    apply not_can2_of
    · intro i; fin_cases i <;> simp <;> omega
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    · intro i j k hij hik hjk hlt; fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp at hij hik hjk hlt ⊢ <;> omega
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
    · intro i j k hij hik hjk; fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp at hij hik hjk ⊢ <;> omega

  have dfs2_mono (k : ℕ) : ∀ x y, dfs2 (k + 1) x y = true → dfs2 k x y = true := by
    induction k with
    | zero =>
      intro x y h
      simp only [ds0, ds1, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      have h0 := h.1.1.1
      unfold can2_2v at h0 ⊢
      rw [show min (min x y) (max x y) = min x y by omega,
          show max (min x y) (max x y) = max x y by omega] at h0
      exact h0
    | succ k ih =>
      intro x y h
      simp only [ds1 (k+1), Bool.and_eq_true] at h
      simp only [ds1 k, Bool.and_eq_true]
      exact ⟨⟨⟨h.1.1.1, ih _ _ h.1.1.2⟩, ih _ _ h.1.2⟩, ih _ _ h.2⟩

  let ok (x A U : ℕ) := 2*x ≤ U ∨ ¬ x ∣ A
  have move_ok (x A U : ℕ) (g : ok x A U) : ok (2*x) A (2*U) := by
    rcases g with h|h
    · exact Or.inl (by omega)
    exact Or.inr fun e => h (dvd_trans (by exact dvd_mul_left x 2) e)
  have pay_ok (x A U : ℕ) (g : ok x A U) (le : x ≤ A) : ok (2*x) (A-x) (2*U) := by
    rcases g with h|h
    · exact Or.inl (by omega)
    refine Or.inr fun e => h ?_
    have f : x ∣ A-x := dvd_trans (dvd_mul_left x 2) e
    simpa only [Nat.sub_add_cancel le] using dvd_add f (dvd_refl x)
  have no_triple (x A U : ℕ) (g : ok x A U) (le : 3*U < 2*A) : 3*x ≠ A := by
    rcases g with h|h
    · omega
    intro e
    apply h
    rw [← e]
    exact dvd_mul_left _ _
  have no_double (x A U : ℕ) (g : ok x A U) (le : 3*U < 2*A) : 2*x ≠ A := by
    rcases g with h|h
    · omega
    intro e
    apply h
    rw [← e]
    exact dvd_mul_left _ _

  let tall (x A B U : ℕ) := 4*x ≤ 3*U ∨ x%5=0 ∧ B%5 ≠ (3*A)%5
  let bal (x y A B t U : ℕ) :=
    3*t+121 ≤ A+B+x+y ∧ x+y ≤ U+51 ∧
    (2*A ≤ B+U ∨ (2*x ≤ U ∧ 2*y ≤ U ∧ 2*(x+y) ≤ U+102)) ∧
    (4*B ≤ 8*A+7*U ∨ 4*(x+y) ≤ U+204 ∨ B%5 ≠ (3*A)%5) ∧
    tall x A B U ∧ tall y A B U
  have bal_sym {x y A B t U : ℕ} (h : bal x y A B t U) : bal y x A B t U := by
    obtain ⟨a,b,c,d,e,f⟩ := h
    exact ⟨by omega,by omega,by omega,by omega,f,e⟩
  have bal_small {x y A B t U : ℕ} (h : bal x y A B t U)
      (le : x ≤ y) (hy : y ≤ U) (low : 2*A ≤ B+2*U) (high : B ≤ 2*A+2*U) :
      bal (2*x) (y-x) A B t (2*U) := by
    obtain ⟨a,b,c,d,e,f⟩ := h
    exact ⟨by omega,by omega,Or.inl (by omega),Or.inl (by omega),
      by unfold tall at *; omega,Or.inl (by omega)⟩
  have bal_a {x y A B t U : ℕ} (h : bal x y A B t U)
      (hx : x ≤ U) (hy : y ≤ U) (le : x ≤ A) (low : 2*A ≤ B+2*U) (high : B ≤ 2*A+2*U) :
      bal (2*x) y (A-x) B t (2*U) := by
    obtain ⟨a,b,c,d,e,f⟩ := h
    refine ⟨by omega, by omega, Or.inl (by omega), ?_, ?_, Or.inl (by omega)⟩
    · unfold tall at e
      omega
    · unfold tall at e ⊢
      omega
  have bal_b {x y A B t U : ℕ} (h : bal x y A B t U)
      (hx : x ≤ U) (hy : y ≤ U) (le : x ≤ B) (high : B ≤ 2*A+2*U) :
      bal (2*x) y A (B-x) t (2*U) := by
    obtain ⟨a,b,c,d,e,f⟩ := h
    refine ⟨by omega, by omega, ?_, Or.inl (by omega), ?_, Or.inl (by omega)⟩
    · omega
    · unfold tall at e ⊢
      omega
  have bal_big {x y A B t U : ℕ} (h : bal x y A B t U)
      (hx : x ≤ U) (hy : y ≤ U) (le : A ≤ B) :
      bal x y (B-A) (2*A) t (2*U) := by
    obtain ⟨a,b,c,d,e,f⟩ := h
    exact ⟨by omega,by omega,Or.inr (by omega),by omega,Or.inl (by omega),Or.inl (by omega)⟩
  have pair_step_exact (k : ℕ) : ∀ (x y A B t E U : ℕ),
      dfs2 k x y = true →
      x ≤ U → y ≤ U →
      t - E ≤ A → A ≤ t + E →
      2 * t - E ≤ B → B ≤ 2 * t + E →
      E ≤ U →
      2*A ≤ B+2*U → B ≤ 2*A+2*U →
      ok x A U → ok y A U →
      bal x y A B t U →
      11 * (2 ^ k * U) < 4*t →
      ¬ canEmptyWithin (k + 2) ![x, y, A, B] := by
    induction k with
    | zero =>
      intro x y A B t E U hdfs hxU hyU hAl hAh hBl hBh hEU hlow hhigh goodx goody gauge ht
      simp only [pow_zero, one_mul] at ht
      simp only [ds0, ds1, Bool.not_eq_true'] at hdfs
      obtain ⟨a,b,c,d,e,f⟩ := gauge
      exact not_can2_of_pair hdfs (no_double x A U goodx (by omega)) (no_double y A U goody (by omega))
        (by omega) (by omega) (no_triple x A U goodx (by omega))
        (no_triple y A U goody (by omega)) (by omega) (by omega) (by omega) (by omega)
    | succ k ih =>
      intro x y A B t E U hdfs hxU hyU hAl hAh hBl hBh hEU hlow hhigh goodx goody gauge ht
      have ht_step : 11 * (2 ^ k * (2 * U)) < 4*t := by
        have : 2 ^ (k + 1) * U = 2 ^ k * (2 * U) := by rw [pow_succ]; ring
        omega
      have h1pow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hUt : 11 * U < 4*t := by nlinarith
      simp only [ds0, ds1, Bool.and_eq_true, Bool.not_eq_true'] at hdfs
      obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hdfs
      have h0' : ¬ (min x y = 0 ∨ min x y = max x y ∨ 2 * min x y = max x y ∨ 3 * min x y = max x y) := by
        simp only [can2_2v, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h0; omega
      rintro (⟨i, hi⟩ | ⟨b, ⟨i, j, hij, hle, rfl⟩, hb⟩)
      · fin_cases i <;> simp at hi <;> omega
      · fin_cases i <;> fin_cases j <;> first | contradiction | skip
        ·
          change x ≤ y at hle
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 1 (y - x)) at hb
          have hne_eq : (![2 * x, y - x, A, B] : State) =
              Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 1 (y - x) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k (2 * x) (y - x) = true := by simpa [min_eq_left hle, max_eq_right hle] using h1
          exact ih (2 * x) (y - x) A B t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) (by omega) (by omega) (move_ok x A U goodx) (Or.inl (by omega)) (bal_small gauge (by omega) hyU hlow hhigh) ht_step hb
        ·
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 2 (A - x)) at hb
          have hne_eq : (![2 * x, y, A - x, B] : State) =
              Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 2 (A - x) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k (2 * x) y = true := by
            by_cases hxy : x ≤ y
            · simpa [min_eq_left hxy, max_eq_right hxy] using h2
            · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h3
          exact ih (2 * x) y (A - x) B t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) (by omega) (by omega) (pay_ok x A U goodx (by omega)) (Or.inl (by omega)) (bal_a gauge hxU hyU (by omega) hlow hhigh) ht_step hb
        ·
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 3 (B - x)) at hb
          have hne_eq : (![2 * x, y, A, B - x] : State) =
              Function.update (Function.update ![x, y, A, B] 0 (2 * x)) 3 (B - x) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k (2 * x) y = true := by
            by_cases hxy : x ≤ y
            · simpa [min_eq_left hxy, max_eq_right hxy] using h2
            · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h3
          exact ih (2 * x) y A (B - x) t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) (by omega) (by omega) (move_ok x A U goodx) (Or.inl (by omega)) (bal_b gauge hxU hyU (by omega) hhigh) ht_step hb
        ·
          change y ≤ x at hle
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 0 (x - y)) at hb
          have hne_eq : (![x - y, 2 * y, A, B] : State) =
              Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 0 (x - y) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k (x - y) (2 * y) = true := by
            rw [dfs2_comm]; simpa [min_eq_right hle, max_eq_left hle] using h1
          exact ih (x - y) (2 * y) A B t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) (by omega) (by omega) (Or.inl (by omega)) (move_ok y A U goody) (bal_sym (bal_small (bal_sym gauge) (by omega) hxU hlow hhigh)) ht_step hb
        ·
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 2 (A - y)) at hb
          have hne_eq : (![x, 2 * y, A - y, B] : State) =
              Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 2 (A - y) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k x (2 * y) = true := by
            by_cases hxy : x ≤ y
            · simpa [min_eq_left hxy, max_eq_right hxy] using h3
            · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h2
          exact ih x (2 * y) (A - y) B t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) (by omega) (by omega) (Or.inl (by omega)) (pay_ok y A U goody (by omega)) (bal_sym (bal_a (bal_sym gauge) hyU hxU (by omega) hlow hhigh)) ht_step hb
        ·
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 3 (B - y)) at hb
          have hne_eq : (![x, 2 * y, A, B - y] : State) =
              Function.update (Function.update ![x, y, A, B] 1 (2 * y)) 3 (B - y) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq] at hb
          have hd' : dfs2 k x (2 * y) = true := by
            by_cases hxy : x ≤ y
            · simpa [min_eq_left hxy, max_eq_right hxy] using h3
            · rw [dfs2_comm]; simpa [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy)] using h2
          exact ih x (2 * y) A (B - y) t (2 * U) (2 * U) hd' (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) (by omega) (by omega) (Or.inl (by omega)) (move_ok y A U goody) (bal_sym (bal_b (bal_sym gauge) hyU hxU (by omega) hhigh)) ht_step hb
        ·
          change A ≤ x at hle; omega
        ·
          change A ≤ y at hle; omega
        ·
          change canEmptyWithin (k + 2) (Function.update (Function.update ![x, y, A, B] 2 (2 * A)) 3 (B - A)) at hb
          have hne_eq : (![x, y, 2 * A, B - A] : State) =
              Function.update (Function.update ![x, y, A, B] 2 (2 * A)) 3 (B - A) := by
            ext m; fin_cases m <;> rfl
          rw [← hne_eq, perm_swap23] at hb
          have hd_self : dfs2 k x y = true := by
            have h' : dfs2 (k + 1) x y = true := by
              simp only [ds0, ds1, Bool.and_eq_true, Bool.not_eq_true']
              exact ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
            exact dfs2_mono k x y h'
          exact ih x y (B - A) (2 * A) t (2 * U) (2 * U) hd_self (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (le_refl _) (by omega) (by omega) (Or.inl (by omega)) (Or.inl (by omega)) (bal_big gauge hxU hyU (by omega)) ht_step hb
        ·
          change B ≤ x at hle; omega
        ·
          change B ≤ y at hle; omega
        ·
          change B ≤ A at hle; omega

  have dfs2_51_70 : dfs2 8 51 70 = true := by unfold dfs2 can2_2v; decide +kernel
  intro hall
  let q := (S - 121) / 3
  let r := (S - 121) % 3
  have hr : r ≤ 2 := by omega
  obtain ⟨A,low,hi,sx,sy,sz⟩ : ∃ A : ℕ, q ≤ A ∧ A ≤ q+3 ∧ ¬51 ∣ A ∧ ¬70 ∣ A ∧
      (S-121-A)%5 ≠ (3*A)%5 := by
    have big : 3*q+121 ≤ S := by omega
    by_cases h0 : ¬51 ∣ (q+0) ∧ ¬70 ∣ (q+0) ∧ (S-121-(q+0))%5 ≠ (3*(q+0))%5
    · exact ⟨(q+0),by omega,by omega,h0⟩
    by_cases h1 : ¬51 ∣ (q+1) ∧ ¬70 ∣ (q+1) ∧ (S-121-(q+1))%5 ≠ (3*(q+1))%5
    · exact ⟨(q+1),by omega,by omega,h1⟩
    by_cases h2 : ¬51 ∣ (q+2) ∧ ¬70 ∣ (q+2) ∧ (S-121-(q+2))%5 ≠ (3*(q+2))%5
    · exact ⟨(q+2),by omega,by omega,h2⟩
    exact ⟨q+3,by omega,by omega,by omega,by omega,by omega⟩
  let B := S - 121 - A
  have hsum : total ![51, 70, A, B] = S := by
    simp [total, Fin.sum_univ_four,B]; omega
  have hq : 11 * (2 ^ 8 * 70) < 4*q := by omega
  have gauge : bal 51 70 A B q 70 :=
    ⟨by unfold B; omega, by decide, Or.inl (by unfold B; omega),
     Or.inl (by unfold B; omega), Or.inl (by decide), Or.inr ⟨by decide,sz⟩⟩
  have hfail := pair_step_exact 8 51 70 A B q 3 70 dfs2_51_70
    (by omega) (by omega) (by omega) (by omega) (by unfold B; omega) (by unfold B; omega)
    (by omega) (by unfold B; omega) (by unfold B; omega) (Or.inr sx) (Or.inr sy) gauge hq
  exact hfail (hall _ hsum)

def H1 : Prop := ∀ S : ℕ, 17496 < S → S < 53884 → ¬ diameterAtMost S 10

def H2 : Prop := ∀ S : ℕ, 53884 ≤ S → S < 147964 → S % 3 = 1 → ¬ diameterAtMost S 10

def H3 : Prop := ∀ S : ℕ, 53884 ≤ S → S < 147964 → S % 3 = 2 → ¬ diameterAtMost S 10

def H4 : Prop := ∀ S : ℕ, 53884 ≤ S → S < 147964 → S % 3 = 0 → ¬ diameterAtMost S 10

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a383586_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 S hlo _hhi
  by_cases h53 : S < 53884
  · exact h1 S hlo h53
  · by_cases h147 : S < 147964
    · have hm : S % 3 = 0 ∨ S % 3 = 1 ∨ S % 3 = 2 := by omega
      rcases hm with r0 | r1 | r2
      · exact h4 S (by omega) h147 r0
      · exact h2 S (by omega) h147 r1
      · exact h3 S (by omega) h147 r2
    · exact far10_147964 S (by omega)

end OMA.R_oeis_a383586_R1_H2_R2_H2_R1_H2_R1
