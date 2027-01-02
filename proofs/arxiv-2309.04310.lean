import OMAStatements.S_arxiv_2309_04310

open OMA.S_arxiv_2309_04310

private lemma gcomp {A X Y : Type} {ops : Operations A} {s : Set (X → A)} {t : Set (Y → A)}
    {p : X → A} (e : Y → X) (hs : ∀ q ∈ s, Generated ops t (fun y => q (e y)))
    (hp : Generated ops s p) : Generated ops t (fun y => p (e y)) := by
  induction hp with
  | seed h => exact hs _ h
  | constant a => exact .constant a
  | apply ho f _ ih => exact .apply ho (fun i y => f i (e y)) ih

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_04310.main := by
  classical
  intro A _ ops hm
  have upres {p : A → A} (hp : UnaryPolynomial ops p) {x y : A} : Principal ops x y (p x) (p y) := fun c hxy => by
    induction hp with
    | seed h => obtain rfl := Set.mem_singleton_iff.1 h; exact hxy
    | constant a => exact c.eqv.refl a
    | apply ho f _ ih => exact c.compatible ho (fun i => f i x) (fun i => f i y) ih
  have lift {S : Set A} {q : S → A} (hq : Generated ops ({Subtype.val} : Set (S → A)) q) :
      ∃ p : A → A, UnaryPolynomial ops p ∧ ∀ a : S, p a.1 = q a := by
    induction hq with
    | seed h => obtain rfl := Set.mem_singleton_iff.1 h; exact ⟨id, .seed (by simp), fun _ => rfl⟩
    | constant a => exact ⟨fun _ => a, .constant a, fun _ => rfl⟩
    | @apply n o ho f _ ih =>
      choose p hp heq using ih
      exact ⟨fun a => o fun i => p i a, .apply ho p hp, fun a => congrArg o (funext fun i => heq i a)⟩
  constructor
  · intro h x u v
    let D : Finset A := Finset.univ.filter (· ∈ TripleDomain ops x u v)
    obtain ⟨p, hp, heq⟩ := h D (spike x u v) fun a ha b hb c hab => by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      by_cases hax : a = x <;> by_cases hbx : b = x
      · simp [spike, hax, hbx, c.eqv.refl]
      · subst a; simpa [spike, hbx] using c.eqv.symm ((hb.resolve_left hbx) c hab)
      · subst b; simpa [spike, hax] using (ha.resolve_left hax) c (c.eqv.symm hab)
      · simp [spike, hax, hbx, c.eqv.refl]
    have hrest := gcomp (Subtype.val : TripleDomain ops x u v → A)
      (t := ({Subtype.val} : Set (TripleDomain ops x u v → A)))
      (fun q hq => by obtain rfl := Set.mem_singleton_iff.1 hq; exact .seed (by simp)) hp
    change Generated ops ({Subtype.val} : Set (TripleDomain ops x u v → A)) _
    exact (funext fun a => heq a.1 (by simp [D, a.2]) : (fun a : TripleDomain ops x u v => p a.1) = _) ▸ hrest
  · obtain ⟨m, hm, hleft, hright⟩ := hm
    intro h D f
    induction D using Finset.induction_on with
    | empty => intro _; exact ⟨id, .seed (by simp), by simp⟩
    | @insert x D hxD ih =>
      intro hf
      obtain ⟨p, hp, heq⟩ := ih fun a ha b hb =>
        hf a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      obtain ⟨s, hs, hspike⟩ := lift (h x (p x) (f x))
      refine ⟨fun a => m ![p a, p x, s a], gcomp (fun a => ![p a, p x, s a]) ?_ hm, fun a ha => ?_⟩
      · rintro _ ⟨i, rfl⟩; fin_cases i
        · exact hp
        · exact .constant (p x)
        · exact hs
      · rcases Finset.mem_insert.1 ha with rfl | ha
        · simpa [show s a = f a by simpa [spike] using hspike ⟨a, Or.inl rfl⟩] using hright (f a) (p a)
        · have hax : a ≠ x := fun e => hxD (e ▸ ha)
          have hpr : Principal ops x a (p x) (f x) := fun c hxa =>
            c.eqv.trans (heq a ha ▸ upres hp c hxa)
              (c.eqv.symm (hf x (Finset.mem_insert_self x D) a (Finset.mem_insert_of_mem ha) c hxa))
          simpa [show s a = p x by simpa [spike, hax] using hspike ⟨a, Or.inr hpr⟩, heq a ha] using hleft (p a) (p x)
