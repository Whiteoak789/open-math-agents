import OMAStatements.S_mo_319127
-- Source: https://mathoverflow.net/questions/319127
-- Credit: @Kay0k1
open OMA.S_mo_319127

private lemma habs {M : Type} (E : M → M → Prop) (v : M) (hR : Reflection E v) (f : Fml) :
    ∀ env : ℕ → M, (∀ i, E (env i) v) → (Sat E (fun y => E y v) f env ↔ Sat E (fun _ => True) f env) := by
  induction f with
  | eq | mem => intro _ _; exact Iff.rfl
  | neg _ ih => intro _ h; exact not_congr (ih _ h)
  | conj _ _ ih1 ih2 => intro _ h; exact and_congr (ih1 _ h) (ih2 _ h)
  | ex f ih =>
    intro env h
    have hc y (hy : E y v) : ∀ i, E (cons y env i) v | 0 => hy | n + 1 => h n
    exact ⟨fun ⟨y, hy, hs⟩ => ⟨y, trivial, (ih _ (hc y hy)).1 hs⟩,
      fun ⟨y, _, hs⟩ => let ⟨z, hz, hs'⟩ := hR f env h ⟨y, hs⟩; ⟨z, hz, (ih _ (hc z hz)).2 hs'⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_319127.main := by
  refine ⟨fun _ E v hR _ f env h => habs E v hR f env h, fun M E v hR hne hext hsub hfound hinter hsing => ?_⟩
  have htr x z (hx : E x v) (hz : E z x) : E z v := by
    by_contra hzv; obtain ⟨t, ht⟩ := hinter x
    have htv := hsub x t (fun w hw => ((ht w).1 hw).2) hx
    obtain ⟨y, hyv, hy⟩ := hR (.conj (.mem 0 1) (.neg (.mem 0 2))) (cons x fun _ => t) (fun | 0 => hx | _ + 1 => htv) ⟨z, hz, fun h => hzv ((ht z).1 h).1⟩
    exact hy.2 ((ht y).2 ⟨hyv, hy.1⟩)
  have hvv : ¬E v v := fun h => by
    obtain ⟨s, hs⟩ := hsing v; have hvs : E v s := (hs v).2 ⟨h, rfl⟩
    obtain ⟨y, hy, hmin⟩ := hfound s ⟨v, hvs⟩
    exact hmin v hvs (((hs y).1 hy).2.symm ▸ h)
  have hout : ∃ c d : M, E c d ∧ ¬E c v := by
    by_contra hc; obtain ⟨a, ha⟩ := hne
    let a1 : Fml := .mem 0 1; let b1 : Fml := .ex (.mem 1 0)
    let phi : Fml := .neg (.ex (.neg (.conj (.neg (.conj a1 (.neg b1))) (.neg (.conj b1 (.neg a1))))))
    have key (y : M) : Sat E (fun _ => True) phi (cons y fun _ => a) ↔ ∀ z, E z y ↔ ∃ w, E z w := by
      simp only [phi, a1, b1, Sat, cons, true_and]
      refine ⟨fun h z => by by_contra hz; exact h ⟨z, fun hi => hz ⟨fun h1 => by by_contra h3; exact hi.1 ⟨h1, h3⟩, fun h2 => by by_contra h3; exact hi.2 ⟨h2, h3⟩⟩⟩,
        fun h ⟨z, hz⟩ => hz ⟨fun h1 => h1.2 ((h z).1 h1.1), fun h1 => h1.2 ((h z).2 h1.1)⟩⟩
    have hv z : E z v ↔ ∃ w, E z w := ⟨fun h => ⟨v, h⟩, fun ⟨w, hw⟩ => by by_contra h; exact hc ⟨z, w, hw, h⟩⟩
    obtain ⟨y, hyv, hy⟩ := hR phi (fun _ => a) (fun _ => ha) ⟨v, (key v).2 hv⟩
    exact hvv (hext y v (fun z => ((key y).1 hy z).trans (hv z).symm) ▸ hyv)
  refine ⟨htr, hvv, hout, fun x => ?_⟩
  obtain ⟨a, ha⟩ := hne; let sig : Fml := .neg (.ex (.neg (.ex (.mem 1 0))))
  have hU := (habs E v hR sig (fun _ => a) (fun _ => ha)).1 <| by
    simp only [sig, Sat, cons]; rintro ⟨z, hz, hno⟩
    obtain ⟨s, hs⟩ := hsing z; obtain ⟨y, hyv, hy⟩ := hR (.mem 1 0) (fun _ => z) (fun _ => hz) ⟨s, (hs z).2 ⟨hz, rfl⟩⟩
    exact hno ⟨y, hyv, hy⟩
  simp only [sig, Sat, cons, true_and] at hU; by_contra hc; exact hU ⟨x, hc⟩
