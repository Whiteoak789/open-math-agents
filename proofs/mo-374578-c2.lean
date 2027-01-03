import OMAStatements.S_mo_374578_c2

open OMA.S_mo_374578_c2

theorem OMA.solution : type_of% @OMA.S_mo_374578_c2.main := by
  intro P A V e d hde hed
  constructor
  · intro s
    refine ⟨fun p => d p (s p), fun p => (hed p (s p)).symm, ?_⟩
    intro g hg
    funext p
    exact (hde p (g p)).symm.trans (congrArg (d p) (hg p).symm)
  · intro x y hxy
    constructor
    · intro h a b
      classical
      let f : P → A := fun p => if p = x then a else b
      obtain ⟨c, hc⟩ := h (fun p => e p (f p))
      have coeff (p : P) : f p = c :=
        (hde p (f p)).symm.trans ((congrArg (d p) (hc p)).trans (hde p c))
      have ha : a = c := by simpa [f] using coeff x
      have hb : b = c := by simpa [f, Ne.symm hxy] using coeff y
      exact ha.trans hb.symm
    · intro h s
      refine ⟨d x (s x), fun p => ?_⟩
      exact (hed p (s p)).symm.trans (congrArg (e p) (h (d p (s p)) (d x (s x))))
