import OMAStatements.S_mo_429057
open OMA.S_mo_429057

private lemma hcoinc {K : Type*} [Field K] (p q : K × K) (x : K) (hne : p.1 ≠ q.1) :
    aff p x = aff q x ↔ x = (q.2 - p.2) / (p.1 - q.1) := by
  unfold aff; rw [eq_div_iff (sub_ne_zero.2 hne)]; constructor <;> intro h <;> linear_combination h

private lemma hword {K : Type*} [Field K] (ws : List (K × K)) (hnz : ∀ p ∈ ws, p.1 ≠ 0) :
    (∀ y, applyWord ws (invWord ws y) = y) ∧ (∀ x, invWord ws (applyWord ws x) = x) := by
  induction ws with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons p ps ih =>
    have hp : p.1 ≠ 0 := hnz p (by simp)
    obtain ⟨ih1, ih2⟩ := ih fun r hr => hnz r (by simp [hr])
    exact ⟨fun y => by simp only [invWord, applyWord]; rw [show aff p (affInv p (invWord ps y)) = invWord ps y by unfold aff affInv; field_simp [hp]; ring, ih1],
      fun x => by simp only [applyWord, invWord, ih2]; unfold aff affInv; field_simp [hp]; ring⟩

theorem OMA.solution : type_of% @OMA.S_mo_429057.main :=
  ⟨fun _ _ p q x hne => ⟨hcoinc p q x hne, by have h1 := sub_ne_zero.2 hne; have h2 := sub_ne_zero.2 hne.symm; field_simp [h1, h2]; ring⟩,
   fun _ _ ws x y hnz => let ⟨h1, h2⟩ := hword ws hnz; ⟨h1 y, h2 x, ⟨fun hx => by rw [hx, h1], fun hx => by rw [← hx, h2]⟩⟩,
   fun _ _ ws p q x hnz hne => by
     obtain ⟨h1, h2⟩ := hword ws hnz; rw [hcoinc p q _ hne]
     exact ⟨fun hx => by rw [hx, h1], fun hx => by rw [← hx, h2]⟩,
   fun a b y ha0 ha1 => by
     dsimp only
     have h1a : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha1)
     have hst (z : ℝ) : affInv (a, b) z - b / (1 - a) = (z - b / (1 - a)) / a := by unfold affInv; field_simp [ha0, h1a]; ring
     have hit (n : ℕ) : |(affInv (a, b))^[n] y - b / (1 - a)| = |y - b / (1 - a)| / |a| ^ n := by
       induction n with | zero => simp | succ n ih => rw [Function.iterate_succ_apply', hst, abs_div, ih, pow_succ, div_div]
     exact ⟨hit, fun halt hne => (Filter.Tendsto.const_mul_atTop (abs_pos.2 (sub_ne_zero.2 hne))
       (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ (abs_pos.2 ha0)).2 halt))).congr fun n => by rw [hit, inv_pow, ← div_eq_mul_inv]⟩⟩
