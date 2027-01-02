import OMAReductions.R_oeis_a214280_c2_R1_H1_R1

-- Starting prime from OEIS A005602, https://oeis.org/A005602.
-- The prime certificates and the descendant paths are checked below.
open OMA.S_oeis_a214280_c2

private def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => a ^ e % p
  | k + 1, e => ((residue p a k (e / 2)) ^ 2 * a ^ (e % 2)) % p

private lemma lift_residue (p a k e : ℕ) :
    (residue p a k e : ZMod p) = (a : ZMod p) ^ e := by
  induction k generalizing e with
  | zero => rw [residue, ZMod.natCast_mod, Nat.cast_pow]
  | succ k ih =>
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih, Nat.cast_pow,
      ← pow_mul, ← pow_add, Nat.mul_comm (e / 2), Nat.div_add_mod]

private lemma in_factors {q : ℕ} (hq : q.Prime) (L : List ℕ)
    (hl : ∀ x ∈ L, Nat.Prime x) (hd : q ∣ L.prod) : q ∈ L := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hl x (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun y hy => hl y (List.mem_cons_of_mem x hy)) h))

private lemma certify (p a : ℕ) (L : List ℕ)
    (hl : ∀ x ∈ L, Nat.Prime x) (hp : L.prod = p - 1)
    (h : residue p a 50 (p - 1) = 1)
    (hn : ∀ q ∈ L, residue p a 50 ((p - 1) / q) % p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← lift_residue p a 50, h, Nat.cast_one]
  · intro q hq hd he
    rw [← hp] at hd
    rw [← lift_residue p a 50] at he
    apply hn q (in_factors hq L hl hd)
    simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod] using congrArg ZMod.val he

private lemma p77713 : Nat.Prime 77713 := by
  refine certify 77713 7 [2, 2, 2, 2, 3, 1619] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

private lemma p119678021 : Nat.Prime 119678021 := by
  refine certify 119678021 3 [2, 2, 5, 7, 11, 77713] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact p77713

private lemma p26089808579 : Nat.Prime 26089808579 := by
  refine certify 26089808579 2 [2, 109, 119678021] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · norm_num
  · norm_num
  · exact p119678021

private lemma p52179617159 : Nat.Prime 52179617159 := by
  refine certify 52179617159 13 [2, 26089808579] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact p26089808579

private lemma p104359234319 : Nat.Prime 104359234319 := by
  refine certify 104359234319 7 [2, 52179617159] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact p52179617159

private lemma p208718468639 : Nat.Prime 208718468639 := by
  refine certify 208718468639 7 [2, 104359234319] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact p104359234319

private lemma p417436937279 : Nat.Prime 417436937279 := by
  refine certify 417436937279 13 [2, 208718468639] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact p208718468639

private lemma p834873874559 : Nat.Prime 834873874559 := by
  refine certify 834873874559 7 [2, 417436937279] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact p417436937279

private lemma p1669747749119 : Nat.Prime 1669747749119 := by
  refine certify 1669747749119 7 [2, 834873874559] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact p834873874559

private lemma p3339495498239 : Nat.Prime 3339495498239 := by
  refine certify 3339495498239 23 [2, 1669747749119] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact p1669747749119

private lemma p6678990996479 : Nat.Prime 6678990996479 := by
  refine certify 6678990996479 7 [2, 3339495498239] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact p3339495498239

private lemma p13357981992959 : Nat.Prime 13357981992959 := by
  refine certify 13357981992959 7 [2, 6678990996479] ?_ (by decide) (by decide +kernel) (by decide +kernel)
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · norm_num
  · exact p6678990996479

theorem OMA.solution : OMA.R_oeis_a214280_c2_R1_H1_R1.H1 := by
  intro M hpar hM
  have h1 : Descendant 26089808579 52179617159 :=
    Relation.TransGen.single ⟨p52179617159, Or.inr (by decide)⟩
  have h2 : Descendant 26089808579 104359234319 :=
    Relation.TransGen.tail h1 ⟨p104359234319, Or.inr (by decide)⟩
  have h3 : Descendant 26089808579 208718468639 :=
    Relation.TransGen.tail h2 ⟨p208718468639, Or.inr (by decide)⟩
  have h4 : Descendant 26089808579 417436937279 :=
    Relation.TransGen.tail h3 ⟨p417436937279, Or.inr (by decide)⟩
  have h5 : Descendant 26089808579 834873874559 :=
    Relation.TransGen.tail h4 ⟨p834873874559, Or.inr (by decide)⟩
  have h6 : Descendant 26089808579 1669747749119 :=
    Relation.TransGen.tail h5 ⟨p1669747749119, Or.inr (by decide)⟩
  have h7 : Descendant 26089808579 3339495498239 :=
    Relation.TransGen.tail h6 ⟨p3339495498239, Or.inr (by decide)⟩
  have h8 : Descendant 26089808579 6678990996479 :=
    Relation.TransGen.tail h7 ⟨p6678990996479, Or.inr (by decide)⟩
  have h9 : Descendant 26089808579 13357981992959 :=
    Relation.TransGen.tail h8 ⟨p13357981992959, Or.inr (by decide)⟩
  refine ⟨26089808579, p26089808579, ({52179617159, 104359234319, 208718468639, 417436937279, 834873874559, 1669747749119, 3339495498239, 6678990996479, 13357981992959} : Finset ℕ), ?_, ?_⟩
  · have hc : ({52179617159, 104359234319, 208718468639, 417436937279, 834873874559, 1669747749119, 3339495498239, 6678990996479, 13357981992959} : Finset ℕ).card = 9 := by decide +kernel
    omega
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
    · exact h9
