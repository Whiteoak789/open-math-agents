import OMAStatements.S_mo_310870_c2

open OMA.S_mo_310870_c2
open scoped BigOperators
open Finset

namespace OMA.P_mo_310870_c2

def hist {n q : ℕ} (w : Fin n → Fin q) (a : Fin q) : ℕ :=
  (univ.filter fun x => w x = a).card

theorem hist_sum {n q : ℕ} (w : Fin n → Fin q) : ∑ a, hist w a = n := by
  simpa [hist] using (card_eq_sum_card_fiberwise
    (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin q)))
    (f := w) (fun _ _ => mem_univ _)).symm

def tagFiber {α : Type} {β : α → Type} (a : α) :
    {x : Sigma β // x.1 = a} ≃ β a where
  toFun := fun ⟨⟨b, x⟩, h⟩ => h ▸ x
  invFun := fun x => ⟨⟨a, x⟩, rfl⟩
  left_inv := by rintro ⟨⟨b, x⟩, rfl⟩; rfl
  right_inv := fun _ => rfl

theorem hist_card {n q : ℕ} (h : Fin q → ℕ) (hs : ∑ a, h a = n) :
    Fintype.card {w : Fin n → Fin q // ∀ a, hist w a = h a} *
      (∏ a, (h a).factorial) = n.factorial := by
  classical
  let W := {w : Fin n → Fin q // ∀ a, hist w a = h a}
  let D := Σ a, Fin (h a)
  let F (w : W) := ∀ a, {x // w.1 x = a} ≃ Fin (h a)
  have hf (w : W) : Fintype.card (F w) = ∏ a, (h a).factorial := by
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro a _
    have ha : Fintype.card {x // w.1 x = a} = h a :=
      (Fintype.card_subtype _).trans (w.2 a)
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq ha), ha]
  let pack (w : Σ w : W, F w) : Fin n ≃ D :=
    (Equiv.sigmaFiberEquiv w.1.1).symm.trans (Equiv.sigmaCongrRight w.2)
  have hp : Function.Bijective pack := by
    constructor
    · rintro ⟨w, f⟩ ⟨v, g⟩ e
      have hw : w = v := Subtype.ext (funext fun x => congrArg (fun p : Fin n ≃ D => (p x).1) e)
      subst v
      congr 1
      funext a
      ext x
      obtain ⟨x, rfl⟩ := x
      exact congrArg Fin.val (Sigma.mk.inj_iff.mp (congrArg (fun p : Fin n ≃ D => p x) e)).2.eq
    · intro e
      let w (x : Fin n) := (e x).1
      let f (a : Fin q) : {x // w x = a} ≃ Fin (h a) :=
        (e.subtypeEquiv (fun _ => Iff.rfl)).trans (tagFiber a)
      have hw (a : Fin q) : hist w a = h a := by
        simpa [Fintype.card_subtype, hist] using Fintype.card_congr (f a)
      refine ⟨⟨⟨w, hw⟩, f⟩, ?_⟩
      apply Equiv.ext
      intro x
      change Sigma.mk (e x).1 (tagFiber (e x).1 ⟨e x, rfl⟩) = e x
      cases e x
      rfl
  have hd : Fintype.card D = n := by simpa [D, Fintype.card_sigma] using hs
  have he := Fintype.card_congr (Equiv.ofBijective pack hp)
  rw [Fintype.card_sigma, Fintype.card_equiv (Fintype.equivOfCardEq (by simpa using hd.symm)),
    Fintype.card_fin] at he
  simpa [hf, W, F] using he

def code₂ (x : Fin 2 → Bool) : Bool × Fin 2 :=
  (x 0, if x 0 = x 1 then 0 else 1)

def code₃ (x : Fin 3 → Bool) : Bool × Fin 4 :=
  (x 0, if x 0 = x 1 then (if x 0 = x 2 then 0 else 1)
    else if x 0 = x 2 then 2 else 3)

theorem bij₂ : Function.Bijective code₂ := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem bij₃ : Function.Bijective code₃ := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

theorem count_transfer {m n k q : ℕ} {c : (Fin m → Bool) → Bool × Fin q}
    (hc : Function.Bijective c) (h : Fin q → ℕ)
    (H : ∀ t : Fin m → Fin n → Bool, (∀ i j, i < j → agree (t i) (t j) = k) ↔
      ∀ a, hist (fun x => (c (fun i => t i x)).2) a = h a) :
    count m n k = 2 ^ n * Fintype.card {w : Fin n → Fin q // ∀ a, hist w a = h a} := by
  classical
  let e := ((Equiv.piComm (fun (_ : Fin m) (_ : Fin n) => Bool)).trans
    (Equiv.piCongrRight fun _ => Equiv.ofBijective c hc)).trans
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Fin q))
  have eqv := (e.subtypeEquiv (fun t => (H t).trans ⟨fun ht => ⟨True.intro, ht⟩, And.right⟩)).trans
    (Equiv.subtypeProdEquivProd (p := fun _ : Fin n → Bool => True)
      (q := fun w => ∀ a, hist w a = h a))
  simpa [count, Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun] using
    Fintype.card_congr eqv

theorem agree_hist {m n q : ℕ} (t : Fin m → Fin n → Bool)
    (c : (Fin m → Bool) → Bool × Fin q) (i j : Fin m) (s : Finset (Fin q))
    (H : ∀ x, x i = x j ↔ (c x).2 ∈ s) :
    agree (t i) (t j) = ∑ a ∈ s, hist (fun z => (c (fun l => t l z)).2) a := by
  simp only [agree, hist, sum_card_fiberwise_eq_card_filter]
  congr 1
  ext x
  simp [H (fun l => t l x)]

theorem count_pos {m n k : ℕ} (h : 0 < count m n k) :
    ∃ t : Fin m → Fin n → Bool, ∀ i j, i < j → agree (t i) (t j) = k := by
  simpa [count, card_pos, Finset.Nonempty] using h

theorem two (n k : ℕ) : count 2 n k = 2 ^ n * n.choose k := by
  have H (t : Fin 2 → Fin n → Bool) : agree (t 0) (t 1) =
      hist (fun z => (code₂ (fun i => t i z)).2) 0 := by
    simpa using agree_hist t code₂ 0 1 {0} (by decide +kernel)
  by_cases hk : k ≤ n
  · have hc := count_transfer (n := n) (k := k) bij₂ ![k, n-k] (by
      intro t
      have hs := hist_sum (fun z => (code₂ (fun i => t i z)).2)
      rw [Fin.sum_univ_two] at hs
      simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num [H t]
      omega)
    have hf := hist_card (n := n) ![k, n-k] (by simp [Fin.sum_univ_two, Nat.add_sub_of_le hk])
    rw [Fin.prod_univ_two] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    have hg := Nat.choose_mul_factorial_mul_factorial hk
    rw [mul_assoc] at hg
    rw [hc, mul_right_inj' (by positivity : 2 ^ n ≠ 0)]
    exact mul_right_cancel₀ (by positivity) (hf.trans hg.symm)
  · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
    by_contra! hn
    obtain ⟨t, ht⟩ := count_pos (Nat.pos_of_ne_zero hn)
    have he := ht 0 1 (by decide)
    have hb := card_filter_le (univ : Finset (Fin n)) (fun x => t 0 x = t 1 x)
    change agree (t 0) (t 1) ≤ (univ : Finset (Fin n)).card at hb
    simp [he] at hb
    omega

theorem three_spec {n k : ℕ} (t : Fin 3 → Fin n → Bool) :
    (∀ i j, i < j → agree (t i) (t j) = k) ↔
    (k ≤ n ∧ n ≤ 3 * k ∧ (3 * k - n) % 2 = 0) ∧
      (∀ a, hist (fun z => (code₃ (fun i => t i z)).2) a =
        ![(3*k-n)/2, (n-k)/2, (n-k)/2, (n-k)/2] a) := by
  let w (z : Fin n) := (code₃ (fun i => t i z)).2
  have h01 : agree (t 0) (t 1) = hist w 0 + hist w 1 := by
    simpa [w, sum_pair (show (0 : Fin 4) ≠ 1 by decide)] using
      agree_hist t code₃ 0 1 {0, 1} (by decide +kernel)
  have h02 : agree (t 0) (t 2) = hist w 0 + hist w 2 := by
    simpa [w, sum_pair (show (0 : Fin 4) ≠ 2 by decide)] using
      agree_hist t code₃ 0 2 {0, 2} (by decide +kernel)
  have h12 : agree (t 1) (t 2) = hist w 0 + hist w 3 := by
    simpa [w, sum_pair (show (0 : Fin 4) ≠ 3 by decide)] using
      agree_hist t code₃ 1 2 {0, 3} (by decide +kernel)
  have hs := hist_sum w
  rw [Fin.sum_univ_four] at hs
  change _ ↔ _ ∧ (∀ a, hist w a = _)
  constructor
  · intro h
    have e₀ := h 0 1 (by decide)
    have e₁ := h 0 2 (by decide)
    have e₂ := h 1 2 (by decide)
    rw [h01] at e₀
    rw [h02] at e₁
    rw [h12] at e₂
    have f₀ : hist w 0 = (3*k-n)/2 := by omega
    have f₁ : hist w 1 = (n-k)/2 := by omega
    have f₂ : hist w 2 = (n-k)/2 := by omega
    have f₃ : hist w 3 = (n-k)/2 := by omega
    refine ⟨by omega, ?_⟩
    intro a
    fin_cases a
    · exact f₀
    · exact f₁
    · exact f₂
    · exact f₃
  · rintro ⟨h, e⟩ i j hij
    have e₀ : hist w 0 = (3*k-n)/2 := e 0
    have e₁ : hist w 1 = (n-k)/2 := e 1
    have e₂ : hist w 2 = (n-k)/2 := e 2
    have e₃ : hist w 3 = (n-k)/2 := e 3
    have f₁ : agree (t 0) (t 1) = k := by omega
    have f₂ : agree (t 0) (t 2) = k := by omega
    have f₃ : agree (t 1) (t 2) = k := by omega
    fin_cases i <;> fin_cases j <;> first | contradiction | exact f₁ | exact f₂ | exact f₃

theorem three_zero (n k : ℕ) (h : ¬ (k ≤ n ∧ n ≤ 3*k ∧ (3*k-n)%2 = 0)) :
    count 3 n k = 0 := by
  by_contra! hn
  obtain ⟨t, ht⟩ := count_pos (Nat.pos_of_ne_zero hn)
  exact h ((three_spec t).mp ht).1

theorem three (n k : ℕ) (h₁ : k ≤ n) (h₂ : n ≤ 3*k) (h₃ : (3*k-n)%2 = 0) :
    count 3 n k * (((3*k-n)/2).factorial * ((n-k)/2).factorial ^ 3) = 2^n * n.factorial := by
  rw [count_transfer bij₃ ![(3*k-n)/2, (n-k)/2, (n-k)/2, (n-k)/2]
    (fun t => by simpa [h₁, h₂, h₃] using three_spec (k := k) t), mul_assoc]
  congr 1
  have hf := hist_card (n := n) ![(3*k-n)/2, (n-k)/2, (n-k)/2, (n-k)/2] (by
    simp [Fin.sum_univ_four]; omega)
  simpa [Fin.prod_univ_four, pow_succ, mul_assoc] using hf

-- Count the ordered pairs of different bits in each column.
theorem plot {m n k : ℕ} (t : Fin m → Fin n → Bool)
    (ht : ∀ i j, i < j → agree (t i) (t j) = k) (hm : 1 ≤ m) (b : ℤ)
    (hb : ∀ x y : ℤ, x+y=m → 4*x*y ≤ b) :
    2 * (m : ℤ) * (m-1) * (n-k) ≤ n*b := by
  classical
  let d (i j : Fin m) (c : Fin n) : ℤ := if t i c ≠ t j c then 1 else 0
  have hr (i j : Fin m) : ∑ c, d i j c = if j = i then 0 else (n : ℤ)-k := by
    by_cases e : j = i
    · subst j; simp [d]
    have he : agree (t i) (t j) = k := by
      rcases lt_or_gt_of_ne e with l | l
      · rw [show agree (t i) (t j) = agree (t j) (t i) by simp [agree, eq_comm]]
        exact ht j i l
      · exact ht i j l
    have hz : (∑ c, (if t i c = t j c then 1 else 0 : ℤ)) = k := by
      exact_mod_cast (Finset.card_filter _ _).symm.trans he
    rw [if_neg e, ← hz, show (n : ℤ) = ∑ _ : Fin n, (1 : ℤ) by simp,
      ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    by_cases h : t i c = t j c <;> simp [d, h]
  have hc (c : Fin n) : 2 * ∑ i, ∑ j, d i j c ≤ b := by
    let a (i : Fin m) : ℤ := if t i c = true then 1 else 0
    let z (i : Fin m) : ℤ := if t i c = false then 1 else 0
    have ha (i : Fin m) : a i + z i = 1 := by
      cases h : t i c <;> simp [a, z, h]
    have he : (∑ i, a i) + ∑ i, z i = (m : ℤ) := by
      rw [← sum_add_distrib]; simp [ha]
    have hd (i j : Fin m) : d i j c = a i * z j + z i * a j := by
      cases h : t i c <;> cases h' : t j c <;> simp [d, a, z, h, h']
    simp_rw [hd, sum_add_distrib, ← mul_sum, ← sum_mul]
    linarith [hb _ _ he]
  have h := sum_le_sum (s := (univ : Finset (Fin n))) (fun c _ => hc c)
  rw [← mul_sum, sum_comm] at h
  simp_rw [sum_comm (s := (univ : Finset (Fin n))), hr] at h
  simp [sum_ite, Finset.filter_ne', mul_assoc, mul_left_comm, mul_comm] at h
  rw [Nat.cast_sub hm, Nat.cast_one] at h
  linarith

theorem bounds {m n k : ℕ} (hm : 1 ≤ m) (hp : 0 < count m n k) :
    (2 ≤ m → (m-2)*n ≤ 2*(m-1)*k) ∧ (Odd m → (m-1)*n ≤ 2*m*k) := by
  obtain ⟨t, ht⟩ := count_pos hp
  constructor
  · intro hm₂
    have h := plot t ht hm ((m : ℤ)^2) (fun x y e => by nlinarith [sq_nonneg (x-y)])
    have h' : (m : ℤ) * (((m : ℤ)-2)*n) ≤ m * (2*((m : ℤ)-1)*k) := by nlinarith
    have hz := le_of_mul_le_mul_left h' (by exact_mod_cast (show 0 < m by omega))
    exact_mod_cast (by simpa [Nat.cast_sub hm₂, Nat.cast_sub hm] using hz :
      ((↑(m-2) : ℤ)*n ≤ 2*(↑(m-1) : ℤ)*k))
  · intro odd
    rcases eq_or_lt_of_le hm with rfl | hm₂
    · simp
    have h := plot t ht hm (((m : ℤ)-1)*(m+1)) (fun x y e => by
      obtain ⟨r, hr⟩ := odd
      have hr' := congrArg (fun z : ℕ => (z : ℤ)) hr
      push_cast at hr'
      have hne : x ≠ y := by omega
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · nlinarith [mul_nonneg (show 0 ≤ y-x-1 by omega) (show 0 ≤ y-x+1 by omega)]
      · nlinarith [mul_nonneg (show 0 ≤ x-y-1 by omega) (show 0 ≤ x-y+1 by omega)])
    have h' : ((m : ℤ)-1) * (((m : ℤ)-1)*n) ≤ ((m : ℤ)-1) * (2*(m : ℤ)*k) := by nlinarith
    have hz := le_of_mul_le_mul_left h' (by
      have hh : (1 : ℤ) < m := by exact_mod_cast hm₂
      omega)
    exact_mod_cast (by simpa [Nat.cast_sub hm] using hz :
      ((↑(m-1) : ℤ)*n ≤ 2*(m : ℤ)*k))

end OMA.P_mo_310870_c2

open OMA.P_mo_310870_c2

theorem OMA.solution : type_of% @OMA.S_mo_310870_c2.main :=
  ⟨two, three_zero, three, fun _ _ _ hm hp => (bounds (by omega) hp).1 hm,
    fun _ _ _ hm ho hp => (bounds hm hp).2 ho⟩
