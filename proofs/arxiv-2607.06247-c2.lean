import OMAStatements.S_arxiv_2607_06247_c2

namespace OMA.S_arxiv_2607_06247_c2.Proof

private lemma plus_e_right (u : Cat) : plus u .e = u := by
  induction u with
  | e => rfl
  | node a b _ ih => simp [plus, ih]

private lemma plus_e_left (u : Cat) : plus .e u = u := rfl

private lemma plus_assoc (u v w : Cat) : plus (plus u v) w = plus u (plus v w) := by
  induction u with
  | e => rfl
  | node a b _ ih => simp [plus, ih]

private lemma plus_ne_e_of_right {u v : Cat} (hv : v ≠ .e) : plus u v ≠ .e := by
  cases u <;> simp [plus, hv]

private lemma size_plus (u v : Cat) : size (plus u v) = size u + size v := by
  induction u with
  | e => simp [plus, size]
  | node a b _ ih =>
    simp [plus, size, ih]
    omega

private lemma minus_ne_e_of_node (a b v : Cat) : minus (.node a b) v ≠ .e := by
  cases b <;> simp [minus]

private lemma minus_node_of_ne_e (a w v : Cat) (hw : w ≠ .e) :
    minus (.node a w) v = .node a (minus w v) := by
  cases w with
  | e => exact (hw rfl).elim
  | node b c => rfl

private lemma minus_e_right (u : Cat) : minus u .e = u := by
  induction u with
  | e => rfl
  | node a b iha ihb =>
    cases b with
    | e => simp [minus, iha]
    | node c d =>
      simp [minus]
      exact ihb

private lemma minus_e_left (u : Cat) : minus .e u = u := rfl

private lemma minus_assoc (u v w : Cat) : minus (minus u v) w = minus u (minus v w) := by
  induction u with
  | e => rfl
  | node a b iha ihb =>
    cases b with
    | e => simp [minus, iha]
    | node c d =>
      simp [minus]
      rw [minus_node_of_ne_e _ _ _ (minus_ne_e_of_node c d v), ihb]

private lemma size_minus (u v : Cat) : size (minus u v) = size u + size v := by
  induction u with
  | e => simp [minus, size]
  | node a b iha ihb =>
    cases b with
    | e =>
      simp [minus, size, iha]
      omega
    | node c d =>
      simp [minus, size] at ihb ⊢
      omega

private lemma minus_plus_of_ne_e (a b v : Cat) (hb : b ≠ .e) :
    minus (plus a b) v = plus a (minus b v) := by
  induction a with
  | e => rfl
  | node x y _ ihy =>
    simp [plus]
    rw [minus_node_of_ne_e _ _ _ (plus_ne_e_of_right hb), ihy]

private lemma minus_lam (u v : Cat) : minus (lam u) v = lam (minus u v) := rfl

private lemma minus_gamma (u v : Cat) : minus (gamma u) v = plus u (lam v) := by
  unfold gamma
  rw [minus_plus_of_ne_e u (lam .e) v (by simp [lam])]
  rfl

private lemma h_lam (u : Cat) : h (lam u) = gamma (h u) := rfl

private lemma h_plus (u v : Cat) : h (plus u v) = minus (h v) (h u) := by
  induction u with
  | e => simp [plus, h, minus_e_right]
  | node a b _ ihb =>
    change minus (h (plus b v)) (gamma (h a)) = minus (h v) (minus (h b) (gamma (h a)))
    rw [ihb, minus_assoc]

private lemma h_gamma (u : Cat) : h (gamma u) = lam (h u) := by
  unfold gamma
  rw [h_plus, h_lam]
  change minus (plus .e (lam .e)) (h u) = lam (h u)
  simp [plus, lam, minus]

private lemma h_eq_e_iff (t : Cat) : h t = .e ↔ t = .e := by
  cases t with
  | e => simp [h]
  | node a b =>
    constructor
    · intro h0
      cases hb : h b with
      | e =>
        simp [h, hb, minus, gamma] at h0
        exact (plus_ne_e_of_right (by simp [lam]) h0).elim
      | node x y =>
        simp [h, hb] at h0
        exact (minus_ne_e_of_node x y _ h0).elim
    · intro h0
      exact (Cat.noConfusion h0)

private lemma h_minus (u v : Cat) : h (minus u v) = plus (h v) (h u) := by
  induction u with
  | e => simp [minus, h, plus_e_right]
  | node a b iha ihb =>
    cases b with
    | e =>
      change h (lam (minus a v)) = plus (h v) (h (lam a))
      rw [h_lam, iha, h_lam]
      unfold gamma
      exact plus_assoc _ _ _
    | node c d =>
      change minus (h (minus (.node c d) v)) (gamma (h a)) =
        plus (h v) (minus (h (.node c d)) (gamma (h a)))
      rw [ihb]
      have hne : h (.node c d) ≠ .e := by
        intro h0
        exact Cat.noConfusion ((h_eq_e_iff _).mp h0)
      rw [minus_plus_of_ne_e (h v) (h (.node c d)) (gamma (h a)) hne]

private lemma h_plus_lam (u v : Cat) : h (plus u (lam v)) = plus (h v) (lam (h u)) := by
  rw [h_plus, h_lam, minus_gamma]

private lemma h_h (t : Cat) : h (h t) = t := by
  induction t with
  | e => rfl
  | node u v ihu ihv =>
    simp [h, h_minus, h_gamma, ihu, ihv, lam, plus]

private lemma size_h (t : Cat) : size (h t) = size t := by
  induction t with
  | e => rfl
  | node u v ihu ihv =>
    simp [h, size_minus, gamma, size_plus, ihu, ihv, lam, size]
    omega

private lemma exists_last_return {t : Cat} (ht : t ≠ .e) : ∃ u v : Cat, t = plus u (lam v) := by
  induction t with
  | e => exact (ht rfl).elim
  | node a b _ ihb =>
    cases b with
    | e => exact ⟨.e, a, rfl⟩
    | node c d =>
      obtain ⟨u, v, huv⟩ := ihb (by simp)
      refine ⟨.node a u, v, ?_⟩
      simp [plus, huv]

private lemma plus_lam_inj {u v u' v' : Cat} (heq : plus u (lam v) = plus u' (lam v')) :
    u = u' ∧ v = v' := by
  induction u generalizing u' with
  | e =>
    cases u' with
    | e =>
      simp [plus, lam] at heq
      exact ⟨rfl, heq⟩
    | node a b =>
      simp [plus, lam] at heq
      exact (plus_ne_e_of_right (by simp) heq.2.symm).elim
  | node a b _ ihb =>
    cases u' with
    | e =>
      simp [plus, lam] at heq
      exact (plus_ne_e_of_right (by simp) heq.2).elim
    | node a' b' =>
      simp [plus] at heq
      obtain ⟨hb, hv⟩ := ihb heq.2
      exact ⟨by simp [heq.1, hb], hv⟩

private lemma fixed_point_iff (t : Cat) : h t = t ↔ t = .e ∨ ∃ u : Cat, t = plus u (lam (h u)) := by
  constructor
  · intro ht
    by_cases he : t = .e
    · exact Or.inl he
    · right
      obtain ⟨u, v, rfl⟩ := exists_last_return he
      rw [h_plus_lam] at ht
      obtain ⟨_, hv⟩ := plus_lam_inj ht
      exact ⟨u, by rw [hv]⟩
  · rintro (rfl | ⟨u, rfl⟩)
    · rfl
    · rw [h_plus_lam, h_h]

private lemma fixed_point_unique (u v : Cat)
    (heq : plus u (lam (h u)) = plus v (lam (h v))) : u = v :=
  (plus_lam_inj heq).1

private lemma fixed_point_odd_size (t : Cat) (hfix : h t = t) (hne : t ≠ .e) : Odd (size t) := by
  rcases (fixed_point_iff t).mp hfix with rfl | ⟨u, rfl⟩
  · exact (hne rfl).elim
  · refine ⟨size u, ?_⟩
    simp [size_plus, lam, size, size_h]
    omega

private lemma rpath_plus_of_ne_e (u v : Cat) (hv : v ≠ .e) : rpath (plus u v) = rpath v := by
  induction u with
  | e => rfl
  | node a b _ ihb =>
    simp [plus]
    have hne : plus b v ≠ .e := plus_ne_e_of_right hv
    cases hp : plus b v with
    | e => exact (hne hp).elim
    | node c d =>
      rw [hp] at ihb
      simpa [rpath] using ihb

private lemma rpath_node_of_ne_e (a w : Cat) (hw : w ≠ .e) : rpath (.node a w) = rpath w := by
  cases w with
  | e => exact (hw rfl).elim
  | node c d => rfl

private lemma leaves_node_of_ne_e (a w : Cat) (hw : w ≠ .e) :
    leaves (.node a w) = leaves a + leaves w := by
  cases w with
  | e => exact (hw rfl).elim
  | node c d => rfl

private lemma rpath_minus (u v : Cat) : rpath (minus u v) = rpath u + rpath v := by
  induction u with
  | e => simp [minus, rpath]
  | node a b iha ihb =>
    cases b with
    | e =>
      simp [minus, rpath, iha]
      omega
    | node c d =>
      simp [minus]
      rw [rpath_node_of_ne_e _ _ (minus_ne_e_of_node c d v), ihb]
      rfl

private lemma rpath_gamma (t : Cat) : rpath (gamma t) = 1 := by
  unfold gamma
  rw [rpath_plus_of_ne_e t (lam .e) (by simp [lam])]
  rfl

private lemma rpath_h (t : Cat) : rpath (h t) = subtrees t := by
  induction t with
  | e => rfl
  | node u v _ ihv =>
    simp [h, rpath_minus, rpath_gamma, ihv, subtrees]
    omega

private lemma subtrees_h (t : Cat) : subtrees (h t) = rpath t := by
  have := rpath_h (h t)
  rw [h_h] at this
  exact this.symm

private lemma leaves_minus (u v : Cat) : leaves (minus u v) + 1 = leaves u + leaves v := by
  induction u with
  | e =>
    simp [minus, leaves]
    omega
  | node a b iha ihb =>
    cases b with
    | e =>
      simp [minus, leaves, iha]
    | node c d =>
      simp [minus]
      rw [leaves_node_of_ne_e _ _ (minus_ne_e_of_node c d v)]
      change leaves a + leaves (minus (.node c d) v) + 1 =
        (leaves a + leaves (.node c d)) + leaves v
      omega

private lemma leaves_plus_of_ne_e {u v : Cat} (hu : u ≠ .e) (hv : v ≠ .e) :
    leaves (plus u v) = leaves u + leaves v := by
  induction u with
  | e => exact (hu rfl).elim
  | node a b _ ihb =>
    cases b with
    | e =>
      simp [plus]
      rw [leaves_node_of_ne_e _ _ hv]
      rfl
    | node c d =>
      have h1 := ihb (by simp)
      simp [plus] at h1
      simp [plus, leaves, h1]
      omega

private lemma leaves_h_eq_internal {t : Cat} (ht : t ≠ .e) : leaves (h t) = internal t := by
  have hgamma_leaves : ∀ u : Cat,
      (u ≠ .e → leaves (h u) = internal u) → leaves (gamma (h u)) = internal u + 1 := by
    intro u ihu
    by_cases hu : u = .e
    · subst hu
      rfl
    · unfold gamma
      have hne : h u ≠ .e := by
        intro h0
        exact hu ((h_eq_e_iff u).mp h0)
      rw [leaves_plus_of_ne_e hne (by simp [lam]), ihu hu]
      rfl
  induction t with
  | e => exact (ht rfl).elim
  | node u v ihu ihv =>
    cases v with
    | e =>
      change leaves (gamma (h u)) = 1 + internal u
      rw [hgamma_leaves u ihu]
      omega
    | node c d =>
      change leaves (minus (h (.node c d)) (gamma (h u))) =
        internal u + internal (.node c d)
      have h1 := leaves_minus (h (.node c d)) (gamma (h u))
      rw [ihv (by simp), hgamma_leaves u ihu] at h1
      omega

private lemma internal_h_eq_leaves {t : Cat} (ht : t ≠ .e) : internal (h t) = leaves t := by
  have hne : h t ≠ .e := by
    intro h0
    exact ht ((h_eq_e_iff t).mp h0)
  have := leaves_h_eq_internal hne
  rw [h_h] at this
  exact this.symm

private lemma rev_plus (u v : Cat) : rev (plus u v) = plus (rev v) (rev u) := by
  induction u with
  | e => simp [plus, rev, plus_e_right]
  | node a b _ ihb =>
    simp [plus, rev, ihb, plus_assoc]

private lemma rev_lam (u : Cat) : rev (lam u) = lam (rev u) := rfl

private lemma rev_rev (t : Cat) : rev (rev t) = t := by
  induction t with
  | e => rfl
  | node u v ihu ihv =>
    simp [rev, rev_plus, ihu, ihv, lam, plus]

private lemma corev_corev (t : Cat) : corev (corev t) = t := by
  induction t with
  | e => rfl
  | node u v ihu ihv =>
    simp [corev, ihu, ihv]

private lemma h_eq_rev_corev_rev (t : Cat) : h t = rev (corev (rev t)) := by
  have haux : ∀ n : ℕ, ∀ t : Cat, size t = n → h t = rev (corev (rev t)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t hsz
      by_cases ht : t = .e
      · subst ht
        rfl
      · obtain ⟨u, v, rfl⟩ := exists_last_return ht
        have hsize : size u + (1 + size v) = n := by
          simpa [size_plus, lam, size] using hsz
        have ihu : h u = rev (corev (rev u)) := ih (size u) (by omega) u rfl
        have ihv : h v = rev (corev (rev v)) := ih (size v) (by omega) v rfl
        rw [h_plus_lam, rev_plus, rev_lam]
        change plus (h v) (lam (h u)) = rev (corev (plus (lam (rev v)) (rev u)))
        rw [ihu, ihv]
        simp [lam, plus, corev, rev]
  exact haux (size t) t rfl

private lemma donagheyM_inv (t : Cat) : donagheyM (rev (donagheyM (rev t))) = t := by
  simp [donagheyM, rev_rev, h_h]

end OMA.S_arxiv_2607_06247_c2.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06247_c2.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact OMA.S_arxiv_2607_06247_c2.Proof.minus_assoc
  · intro u
    exact ⟨OMA.S_arxiv_2607_06247_c2.Proof.minus_e_right u,
           OMA.S_arxiv_2607_06247_c2.Proof.minus_e_left u⟩
  · exact OMA.S_arxiv_2607_06247_c2.Proof.size_minus
  · exact OMA.S_arxiv_2607_06247_c2.Proof.size_h
  · exact OMA.S_arxiv_2607_06247_c2.Proof.h_h
  · intro u v
    exact ⟨OMA.S_arxiv_2607_06247_c2.Proof.h_plus u v,
           OMA.S_arxiv_2607_06247_c2.Proof.h_minus u v⟩
  · exact OMA.S_arxiv_2607_06247_c2.Proof.h_plus_lam
  · exact OMA.S_arxiv_2607_06247_c2.Proof.fixed_point_iff
  · exact OMA.S_arxiv_2607_06247_c2.Proof.fixed_point_unique
  · exact OMA.S_arxiv_2607_06247_c2.Proof.fixed_point_odd_size
  · intro t
    exact ⟨OMA.S_arxiv_2607_06247_c2.Proof.rpath_h t,
           OMA.S_arxiv_2607_06247_c2.Proof.subtrees_h t⟩
  · intro t ht
    exact ⟨OMA.S_arxiv_2607_06247_c2.Proof.leaves_h_eq_internal ht,
           OMA.S_arxiv_2607_06247_c2.Proof.internal_h_eq_leaves ht⟩
  · intro t
    exact ⟨OMA.S_arxiv_2607_06247_c2.Proof.rev_rev t,
           OMA.S_arxiv_2607_06247_c2.Proof.corev_corev t⟩
  · exact OMA.S_arxiv_2607_06247_c2.Proof.h_eq_rev_corev_rev
  · exact OMA.S_arxiv_2607_06247_c2.Proof.donagheyM_inv
