import OMAStatements.S_oeis_a363414
open OMA.S_oeis_a363414 Finset

private def f (k : ℕ) : ℤ√(-1) := ⟨1, 2 * ((k : ℤ) + 1)⟩
private def g (n : ℕ) : ℤ√(-1) := ∏ k ∈ range n, f k

private lemma imD {s : Finset ℕ} (h : ℕ → ℤ√(-1)) (m : ℤ) (hh : ∀ k ∈ s, m ∣ (h k).im) : m ∣ (∏ k ∈ s, h k).im :=
  prod_induction h (m ∣ ·.im) (fun _ _ hz hw => by rw [Zsqrtd.im_mul]; exact dvd_add (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_left hz _)) (by simp) hh

theorem OMA.solution : type_of% @OMA.S_oeis_a363414.main := by
  intro p hp
  by_cases h2 : p = 2
  · subst h2; exact ⟨3, by norm_num, by decide⟩
  · refine ⟨p - 1, by have := hp.two_le; omega, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, p = 2 * m + 1 := hp.eq_two_or_odd'.resolve_left h2
    have peq (n : ℕ) : prod n = ((g n).re, (g n).im) := by
      induction n with
      | zero => simp [prod, g]
      | succ n ih => rw [prod, ih]; simp only [g, prod_range_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, f]; ext <;> simp <;> ring
    have pair : g (2 * m) = ∏ k ∈ range m, (f k * f (2 * m - 1 - k)) := by
      rw [g, prod_mul_distrib, two_mul, prod_range_add]; congr 1
      rw [← prod_range_reflect]; exact prod_congr rfl fun k hk => by rw [mem_range] at hk; congr 1; omega
    have hpim : (p : ℤ) ∣ (g (p - 1)).im := by
      rw [show p - 1 = 2 * m by omega, pair]
      refine imD _ _ fun k hk => ?_
      rw [mem_range] at hk; rw [Zsqrtd.im_mul]; simp only [f]
      rw [show ((2 * m - 1 - k : ℕ) : ℤ) = 2 * m - 1 - k by rw [Nat.cast_sub (by omega : k ≤ 2 * m - 1), Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring]
      exact ⟨2, by rw [hm]; push_cast; ring⟩
    have h2im : (2 : ℤ) ∣ (g (p - 1)).im := imD _ _ fun k _ => ⟨(k : ℤ) + 1, by simp [f]⟩
    obtain ⟨c, hc⟩ := h2im
    have ha : a (p - 1) = c := by unfold a; rw [peq]; simp only; rw [hc]; omega
    rw [ha]; rw [hc] at hpim
    rcases (Nat.prime_iff_prime_int.1 hp).dvd_or_dvd hpim with h | h
    · have := Int.le_of_dvd (by norm_num) h; have := hp.two_le; omega
    · exact h
