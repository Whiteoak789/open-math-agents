import OMAStatements.S_oeis_a108524_c2
import Mathlib

-- Source: https://oeis.org/A108524
-- Credit: R. J. Mathar; Peter Bala; merged proof by pankajarm; former edition by vivanpoddar and pattie7703

/-!
Proof of the g.f. and of Mathar's recurrence for A108524 (ordered trees with n generators).

Plan. A child of a node has fewer generators than the node, and there are at most as many children
as generators, so there are finitely many trees with at most n generators. With L the g.f. of lists
of trees (by the total number of generators), removing the first tree gives L = 1 + A L, and
comparing a list c with the tree `node c` (they differ only when c has at most one element) gives
2 A = L - 1 + x + x A. Hence Q = 1 - (4 - 2x) A is the square root of 1 - 8x + 4x^2, which gives
the g.f. The recurrence is the derivative of that identity (as in the former proof).
-/

namespace OMA.P_oeis_a108524_c2
open OMA.S_oeis_a108524_c2 OMA.S_oeis_a108524_c2.OTree PowerSeries Finset.HasAntidiagonal
open Classical

lemma gen_pos : ∀ t : OTree, 0 < gen t
  | node [] => by simp [gen]
  | node [t] => by simp [gen]
  | node (t :: u :: l) => by
      have := gen_pos t
      simp only [gen, fGen]
      omega

lemma mem_le (l : List OTree) : l.length ≤ fGen l ∧ ∀ t ∈ l, gen t + l.length ≤ fGen l + 1 := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have := gen_pos t
    simp only [List.length_cons, fGen, List.forall_mem_cons]
    refine ⟨by omega, by omega, fun x hx => ?_⟩
    have := ih.2 x hx
    omega

lemma finL (n m : ℕ) (h : {t : OTree | gen t ≤ n}.Finite) :
    {l : List OTree | l.length ≤ m ∧ ∀ t ∈ l, gen t ≤ n}.Finite := by
  have := h.to_subtype
  refine ((List.finite_length_le {t : OTree | gen t ≤ n} m).image (List.map (↑))).subset
    fun l ⟨h1, h2⟩ => ?_
  lift l to List {t : OTree | gen t ≤ n} using h2
  exact ⟨l, by simpa using h1, rfl⟩

lemma fin : ∀ n : ℕ, {t : OTree | gen t ≤ n}.Finite
  | 0 => Set.finite_empty.subset fun t h => (gen_pos t).not_ge h
  | n + 1 => ((finL n (n + 1) (fin n)).image node).subset fun ⟨c⟩ h => ⟨c, by
      match c, h with
      | [], _ => simp
      | [t], h => simpa [gen] using h
      | t :: u :: l, h =>
        rw [Set.mem_ofPred_eq, gen] at h
        have := mem_le (t :: u :: l)
        refine ⟨this.1.trans h, fun x hx => ?_⟩
        have := this.2 x hx
        simp only [List.length_cons] at this
        omega, rfl⟩

noncomputable def Tf (n : ℕ) : Finset OTree :=
  ((fin n).subset (t := {t | gen t = n}) fun _ h => h.le).toFinset

lemma finF (m : ℕ) : {l | fGen l = m}.Finite :=
  (finL m m (fin m)).subset fun l h => ⟨h ▸ (mem_le l).1, fun t ht => by
    have := (mem_le l).2 t ht
    have := List.length_pos_of_mem ht
    simp at h
    omega⟩

noncomputable def Lf (m : ℕ) : Finset (List OTree) := (finF m).toFinset

lemma a_eq (n : ℕ) : a n = (Tf n).card := Set.ncard_eq_toFinset_card _ _

lemma a_zero : a 0 = 0 := by simp [a, (gen_pos _).ne']

lemma Lf_zero : Lf 0 = {[]} := by
  ext (_ | ⟨t, l⟩) <;> simp [Lf, fGen, (gen_pos _).ne']

lemma Lc_succ (m : ℕ) :
    (Lf (m + 1)).card = ∑ p ∈ antidiagonal m, a (p.1 + 1) * (Lf p.2).card := by
  simp only [a_eq, ← Finset.card_product, ← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun x _ => x.2.1 :: x.2.2) ?_ ?_ ?_
  · rintro ⟨p, t, l⟩ h
    simp [Tf, Lf, fGen] at h ⊢
    omega
  · rintro ⟨p, t, l⟩ h ⟨q, t', l'⟩ h' e
    simp [Tf, Lf] at h h' e
    obtain ⟨rfl, rfl⟩ := e
    obtain rfl : p = q := by ext <;> omega
    rfl
  · rintro (_ | ⟨t, l⟩) h
    · simp [Lf, fGen] at h
    · have := gen_pos t
      simp [Lf, fGen] at h
      refine ⟨⟨(gen t - 1, fGen l), t, l⟩, ?_, rfl⟩
      simp [Tf, Lf]
      omega

lemma key (n : ℕ) : 2 * a (n + 1) = (Lf (n + 1)).card + a n + 0 ^ n := by
  have h1 : Tf (n + 1) = ((Lf (n + 1)).filter (2 ≤ ·.length) ∪
      (Lf n).filter (¬ 2 ≤ ·.length)).image node := by
    ext ⟨c⟩
    rcases c with _ | ⟨t, _ | ⟨u, l⟩⟩ <;> simp [Tf, Lf, gen, fGen, eq_comm]
  have h2 : ∀ m, ((Lf m).filter (¬ 2 ≤ ·.length)).card = a m + 0 ^ m := by
    rintro (_ | m)
    · simp [Lf_zero, a_zero, Finset.filter_singleton]
    · rw [show (Lf (m + 1)).filter (¬ 2 ≤ ·.length) = (Tf (m + 1)).image (fun t => [t]) from ?_,
        Finset.card_image_of_injective _ List.singleton_injective, a_eq]
      · simp
      · ext (_ | ⟨t, _ | ⟨u, l⟩⟩) <;> simp [Tf, Lf, fGen]
  have h3 := (Lf (n + 1)).card_filter_add_card_filter_not (2 ≤ ·.length)
  have h4 := congrArg Finset.card h1
  rw [Finset.card_image_of_injective _ (fun _ _ => OTree.node.inj),
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _), ← a_eq, h2] at h4
  have := h2 (n + 1)
  rw [pow_succ, mul_zero] at this
  omega

noncomputable abbrev As : ℚ⟦X⟧ := mk fun n => (a n : ℚ)
noncomputable abbrev Ls : ℚ⟦X⟧ := mk fun n => ((Lf n).card : ℚ)

lemma S_sq : (1 - (4 - 2 * X) * As) ^ 2 = 1 - 8 * X + 4 * X ^ 2 := by
  have hL : Ls = 1 + As * Ls := by
    ext (_ | m)
    · simp [a_zero, Lf_zero]
    · simp [coeff_mul, Finset.Nat.sum_antidiagonal_succ, a_zero, Lc_succ]
  have hA : As + As = Ls - 1 + X + X * As := by
    ext (_ | n)
    · simp [a_zero, Lf_zero]
    · have := congrArg (Nat.cast : ℕ → ℚ) (key n)
      simp [coeff_X, zero_pow_eq] at this ⊢
      linear_combination this
  linear_combination (4 * X - 8) * ((1 - As) * hA + hL)

end OMA.P_oeis_a108524_c2

open OMA.P_oeis_a108524_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a108524_c2.main := by
  refine ⟨fun Q hQ hc => ?_, fun n hn => ?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hQ.trans S_sq.symm) with rfl | rfl
    · ring
    · norm_num [a_zero] at hc
  · obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
    have h := congrArg (d⁄dX ℚ) S_sq
    simp [← map_ofNat C, sq] at h
    simp only [map_ofNat] at h
    have q : C 68 * d⁄dX ℚ As * X - C 8 * d⁄dX ℚ As - C 64 * d⁄dX ℚ As * X ^ 2
        + C 16 * d⁄dX ℚ As * X ^ 3 - C 28 * As + C 16 * As * X = C 8 * X - C 8 := by
      simp only [map_ofNat]
      linear_combination (1 - (4 - 2 * X) * As) * h - 2 * (2 * As - (4 - 2 * X) * d⁄dX ℚ As) * S_sq
    have c := congrArg (coeff (k + 3)) q
    simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
    linear_combination -1 / 4 * c
