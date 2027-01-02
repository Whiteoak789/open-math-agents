import OMAReductions.R_oeis_a357377_R1_H1_R1
import Mathlib

open OMA.S_oeis_a357377

private lemma not_infix_of_lt_length {α : Type} {p s : List α}
    (h : s.length < p.length) : ¬ p.IsInfix s := by
  intro ⟨u, v, huv⟩
  have hlen := congrArg List.length huv
  simp only [List.length_append] at hlen
  omega

private lemma dstr_long {x L : ℕ} (hx : 10 ^ L ≤ x) :
    L < (dstr x).length := by
  have hx0 : x ≠ 0 := by
    have : 0 < 10 ^ L := by positivity
    omega
  unfold dstr
  rw [if_neg hx0, List.length_reverse]
  exact (Nat.lt_digits_length_iff (b := 10) (by decide) x).mpr hx

private lemma mem_le_foldr (l : List ℕ) {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr Nat.max 0 := by
  induction l with
  | nil => cases hx
  | cons y t ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

private lemma candidate_nonempty (l : List ℕ) :
    {m : ℕ | 0 < m ∧ m ∉ l ∧
      ¬ List.IsInfix (dstr (Int.natAbs ((m : ℤ) - (l.headD 0 : ℤ))))
        (l.reverse.flatMap dstr)}.Nonempty := by
  let cat := l.reverse.flatMap dstr
  let L := cat.length
  let head := l.headD 0
  let m := l.foldr Nat.max 0 + (10 ^ L + head) + 1
  refine ⟨m, ?_, ?_, ?_⟩
  · dsimp [m]
    exact Nat.succ_pos _
  · intro hm
    have hle := mem_le_foldr l hm
    have hlt : l.foldr Nat.max 0 < m := by
      dsimp [m]
      exact Nat.lt_succ_of_le (Nat.le_add_right _ _)
    exact not_le_of_gt hlt hle
  · have hdiff : 10 ^ L ≤ m - head := by
      dsimp [m, head]
      generalize l.foldr Nat.max 0 = f
      generalize 10 ^ L = p
      generalize l.headD 0 = h
      have hsub : f + (p + h) + 1 - h = f + p + 1 := by omega
      rw [hsub]
      have happ : f + p + 1 = (f + 1) + p := by omega
      rw [happ]
      exact Nat.le_add_left p (f + 1)
    have heq : Int.natAbs ((m : ℤ) - (head : ℤ)) = m - head := by
      have hle : head ≤ m := by
        dsimp [m, head]
        generalize l.foldr Nat.max 0 = f
        generalize 10 ^ L = p
        generalize l.headD 0 = h
        omega
      have hcast : ((m : ℤ) - (head : ℤ)) = ((m - head : ℕ) : ℤ) :=
        (Int.ofNat_sub hle).symm
      rw [hcast, Int.natAbs_natCast]
    rw [heq]
    exact not_infix_of_lt_length (by simpa [cat, L] using dstr_long hdiff)

private lemma next_spec (l : List ℕ) :
    0 < OMA.S_oeis_a357377.next l ∧ OMA.S_oeis_a357377.next l ∉ l := by
  have hmem := Nat.sInf_mem (candidate_nonempty l)
  exact ⟨hmem.1, hmem.2.1⟩

private lemma a_succ (n : ℕ) : a (n + 1) = OMA.S_oeis_a357377.next (terms n) := by
  simp only [a, terms, List.headD_cons]

private lemma mem_terms_le (i j : ℕ) (hij : i ≤ j) : a i ∈ terms j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    simp [a, terms]
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h
      simp [a, terms]
    · have hi : i ≤ j := by omega
      rw [terms]
      exact List.mem_cons_of_mem _ (ih hi)

theorem OMA.solution : OMA.R_oeis_a357377_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n hn
    have hn1 : 1 ≤ n := by simpa using hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [a_succ]
    exact Nat.succ_le_of_lt (next_spec (terms k)).1
  · intro i hi j hj heq
    by_contra hne
    have hlt : i < j ∨ j < i := lt_or_gt_of_ne hne
    rcases hlt with hlt | hlt
    · have hmem := mem_terms_le i (j - 1) (by omega)
      have hsucc : j = (j - 1) + 1 := by omega
      have hfresh := (next_spec (terms (j - 1))).2
      rw [hsucc, a_succ] at heq
      exact hfresh (heq ▸ hmem)
    · have hmem := mem_terms_le j (i - 1) (by omega)
      have hsucc : i = (i - 1) + 1 := by omega
      have hfresh := (next_spec (terms (i - 1))).2
      rw [hsucc, a_succ] at heq
      exact hfresh (heq.symm ▸ hmem)
