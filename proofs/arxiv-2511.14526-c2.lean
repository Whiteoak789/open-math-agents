import OMAStatements.S_arxiv_2511_14526_c2
import Mathlib

namespace EmbEx
open OMA.S_arxiv_2511_14526_c2

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma drop {d : ℕ} {S : Finset (E d)} (h : IsEmbracing d S) :
    ∃ a ∈ S, LinearIndepOn ℝ id ((S.erase a : Finset (E d)) : Set (E d)) := by
  obtain ⟨-, hai, h0⟩ := h
  rw [Finset.mem_convexHull'] at h0
  obtain ⟨w, hw0, hw1, hw⟩ := h0
  obtain ⟨a, haS, hapos⟩ : ∃ a ∈ S, w a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero hcon] at hw1
    exact zero_ne_one hw1
  refine ⟨a, haS, ?_⟩
  rw [linearIndepOn_finset_iff]
  intro g hg
  simp only [id] at hg
  let g' : E d → ℝ := fun x => if x = a then 0 else g x
  have hg' : ∑ x ∈ S, g' x • x = 0 := by
    rw [← Finset.add_sum_erase S _ haS]
    simp only [g', if_true, zero_smul, zero_add]
    rw [← hg]
    exact Finset.sum_congr rfl fun x hx => by rw [if_neg (Finset.ne_of_mem_erase hx)]
  set s := ∑ x ∈ S, g' x with hs
  have key : ∀ x ∈ S, g' x - s * w x = 0 := by
    have := (affineIndependent_iff.1 hai) Finset.univ (fun x => g' x - s * w x)
      (by
        rw [← Finset.sum_coe_sort S] at hw1 hs
        have : ∑ x : (S : Set (E d)), (g' x - s * w x) = s - s * 1 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          congr 1
          · exact hs.symm
          · congr 1
        rw [this]; ring)
      (by
        rw [← Finset.sum_coe_sort S] at hw hg'
        have : ∑ x : (S : Set (E d)), (g' x - s * w x) • (x : E d) = 0 - s • (0 : E d) := by
          simp only [sub_smul, mul_smul]
          rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
          congr 1
          congr 1
        rw [this]; simp)
    intro x hx
    exact this ⟨x, hx⟩ (Finset.mem_univ _)
  have hs0 : s = 0 := by
    have := key a haS
    simp only [g', if_true, zero_sub, neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_right hapos
  intro x hx
  have h1 := key x (Finset.mem_of_mem_erase hx)
  simpa [g', if_neg (Finset.ne_of_mem_erase hx), hs0] using h1

lemma zero_notMem' {d : ℕ} {P : Finset (E d)} (h : LinearIndepOn ℝ id (P : Set (E d))) : (0 : E d) ∉ P :=
  fun h0 => h.ne_zero (i := 0) h0 rfl

lemma cone {d : ℕ} {P : Finset (E d)} (h : LinearIndepOn ℝ id (P : Set (E d))) (hc : P.card = d) :
    IsEmbracing d (insert 0 P) := by
  have h0 := zero_notMem' h
  refine ⟨by rw [Finset.card_insert_of_notMem h0, hc], ?_, subset_convexHull _ _ (by simp)⟩
  have := (linearIndependent_set_iff_affineIndependent_vadd_union_singleton ℝ (s := (P : Set (E d)))
    (fun v hv hv0 => h0 (by subst hv0; exact hv)) (0 : E d)).1 h
  have e : ({(0 : E d)} ∪ (fun v => v +ᵥ (0 : E d)) '' (P : Set (E d))) = ((insert 0 P : Finset (E d)) : Set (E d)) := by
    ext x; simp
  rw [e] at this
  exact this

def R (d : ℕ) (V : Set (E d)) (n : ℕ) (A B : Finset (E d)) : Prop := ∃ T, IsExchangeSequence d V A B n T

lemma R.cons {d : ℕ} {V : Set (E d)} {n : ℕ} {A B C : Finset (E d)} (hA : IsEmbracing d A) (hV : (A : Set (E d)) ⊆ V)
    (hs : ∃ a ∈ A, ∃ b, B = insert b (A.erase a)) (h : R d V n B C) : R d V (n + 1) A C := by
  obtain ⟨T, h0, hn, hg, hst⟩ := h
  refine ⟨fun k => Nat.casesOn k A T, rfl, hn, ?_, ?_⟩
  · rintro (_ | k) hk
    · exact ⟨hA, hV⟩
    · exact hg k (by omega)
  · rintro (_ | k) hk
    · simpa [h0] using hs
    · exact hst k (by omega)

lemma exch {d : ℕ} {P Q : Finset (E d)} (hP : LinearIndepOn ℝ id (P : Set (E d))) (hQ : LinearIndepOn ℝ id (Q : Set (E d)))
    (hPc : P.card = d) (hQc : Q.card = d) {e : E d} (he : e ∈ P) :
    ∃ f ∈ Q, f ∉ P.erase e ∧ LinearIndepOn ℝ id ((insert f (P.erase e) : Finset (E d)) : Set (E d)) := by
  have hE : LinearIndepOn ℝ id ((P.erase e : Finset (E d)) : Set (E d)) := hP.mono (by simp)
  obtain ⟨f, hfQ, hf⟩ : ∃ f ∈ Q, f ∉ Submodule.span ℝ ((P.erase e : Finset (E d)) : Set (E d)) := by
    by_contra hcon
    push Not at hcon
    have h1 : Submodule.span ℝ (Q : Set (E d)) ≤ Submodule.span ℝ ((P.erase e : Finset (E d)) : Set (E d)) :=
      Submodule.span_le.2 hcon
    have h2 := Submodule.finrank_mono h1
    have h3 := finrank_span_finset_eq_card (R := ℝ) (s := Q) hQ
    have h4 := finrank_span_finset_le_card (R := ℝ) (P.erase e)
    have h5 := Finset.card_erase_lt_of_mem he
    unfold Set.finrank at *
    omega
  have hf' : f ∉ P.erase e := fun h => hf (Submodule.subset_span h)
  refine ⟨f, hfQ, hf', ?_⟩
  rw [Finset.coe_insert]
  exact hE.insert (by simpa using hf)

lemma walk {d : ℕ} {V : Set (E d)} {B Q : Finset (E d)} (hV0 : (0 : E d) ∈ V) (hB : IsEmbracing d B) (hBV : (B : Set (E d)) ⊆ V)
    {b : E d} (hb : b ∈ B) (hQe : Q = B.erase b) (hQ : LinearIndepOn ℝ id (Q : Set (E d))) (hQc : Q.card = d) :
    ∀ (m : ℕ) (P : Finset (E d)), (P \ Q).card = m → LinearIndepOn ℝ id (P : Set (E d)) → P.card = d →
      (P : Set (E d)) ⊆ V → R d V (m + 1) (insert 0 P) B := by
  intro m
  induction m with
  | zero =>
    intro P hm hP hPc hPV
    have hPQ : P = Q := Finset.eq_of_subset_of_card_le
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hm)) (by omega)
    subst hPQ
    refine R.cons (cone hP hPc) (by simpa [Set.insert_subset_iff] using ⟨hV0, hPV⟩) ⟨0, by simp, b, rfl⟩ ?_
    refine ⟨fun _ => B, ?_, rfl, fun _ _ => ⟨hB, hBV⟩, by omega⟩
    rw [Finset.erase_insert (zero_notMem' hP), hQe, Finset.insert_erase hb]
  | succ m ih =>
    intro P hm hP hPc hPV
    obtain ⟨e, he⟩ : (P \ Q).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨heP, heQ⟩ := Finset.mem_sdiff.1 he
    obtain ⟨f, hfQ, hfP, hL⟩ := exch hP hQ hPc hQc heP
    have hQV : (Q : Set (E d)) ⊆ V := fun x hx => hBV (by
      rw [hQe] at hx; exact Finset.mem_of_mem_erase hx)
    refine R.cons (cone hP hPc) (by simpa [Set.insert_subset_iff] using ⟨hV0, hPV⟩)
      (B := insert 0 (insert f (P.erase e))) ⟨e, by simp [heP], f, ?_⟩ ?_
    · have : (0 : E d) ≠ e := fun h => zero_notMem' hP (h ▸ heP)
      rw [Finset.erase_insert_of_ne this, Finset.insert_comm]
    · refine ih _ ?_ hL ?_ ?_
      · rw [Finset.insert_sdiff_of_mem _ hfQ, Finset.erase_sdiff_comm, Finset.card_erase_of_mem he]
        omega
      · rw [Finset.card_insert_of_notMem hfP, Finset.card_erase_of_mem heP]
        have := Finset.card_pos.2 ⟨e, heP⟩
        omega
      · intro x hx
        simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_diff] at hx
        rcases hx with rfl | hx
        · exact hQV hfQ
        · exact hPV hx.1

lemma all {d : ℕ} {V : Set (E d)} {A B : Finset (E d)} (hV0 : (0 : E d) ∈ V) (hA : IsEmbracing d A) (hB : IsEmbracing d B)
    (hAV : (A : Set (E d)) ⊆ V) (hBV : (B : Set (E d)) ⊆ V) : ∃ n ≤ d + 2, R d V n A B := by
  obtain ⟨a, ha, hAl⟩ := drop hA
  obtain ⟨b, hb, hBl⟩ := drop hB
  have h1 : (A.erase a).card = d := by rw [Finset.card_erase_of_mem ha, hA.1]; rfl
  have h2 : (B.erase b).card = d := by rw [Finset.card_erase_of_mem hb, hB.1]; rfl
  refine ⟨_, ?_, R.cons hA hAV ⟨a, ha, 0, rfl⟩ (walk hV0 hB hBV hb rfl hBl h2 _ _ rfl hAl h1
    (fun x hx => hAV (Finset.mem_of_mem_erase hx)))⟩
  have := Finset.card_le_card (Finset.sdiff_subset (s := A.erase a) (t := B.erase b))
  omega

end EmbEx

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14526_c2.main := by
  intro d A B hA hB
  refine ⟨EmbEx.all (by simp) hA hB ?_ ?_, fun h0 => EmbEx.all (by simpa using h0) hA hB ?_ ?_⟩
  · exact fun x hx => Or.inr (Or.inl hx)
  · exact fun x hx => Or.inr (Or.inr hx)
  · exact fun x hx => Or.inl hx
  · exact fun x hx => Or.inr hx
