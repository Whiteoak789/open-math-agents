import OMAStatements.S_mo_507295_c2

section
open OMA.S_mo_507295_c2
open scoped ContDiff
open ContinuousAlternatingMap

variable {S : Space} {n : ℕ} {a b : Form n}

private def V (S : Space) (n : ℕ) : Submodule ℝ (Form n) where
  carrier := {a | InvariantForm S.Γ a}
  zero_mem' := ⟨contDiff_const, fun _ _ _ _ _ => rfl⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, fun U f hf x hx =>
    congr($(ha.2 U f hf x hx) + $(hb.2 U f hf x hx))⟩
  smul_mem' r _ ha := ⟨ha.1.const_smul r, fun U f hf x hx => congr(r • $(ha.2 U f hf x hx))⟩

private theorem dadd (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    extDeriv (a + b) = extDeriv a + extDeriv b :=
  funext fun x => extDeriv_add (ha.differentiable (by simp) x) (hb.differentiable (by simp) x)

private theorem two_le : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top

private theorem dd (ha : ContDiff ℝ ∞ a) : extDeriv (extDeriv a) = 0 :=
  extDeriv_extDeriv ha two_le

private theorem dsmooth (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (extDeriv a) := by
  exact (alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp (contDiff_infty_iff_fderiv.mp ha).2

private theorem pull_d (ha : ContDiff ℝ ∞ a) {U f} (hf : FlowMap S.Γ U f) {x} (hx : x ∈ U) :
    extDeriv (fun y => (a (f y)).compContinuousLinearMap (fderiv ℝ f y)) x =
      (extDeriv a (f x)).compContinuousLinearMap (fderiv ℝ f x) :=
  extDeriv_pullback (ha.differentiable (by simp) _) (hf.2.1.contDiffAt (hf.1.mem_nhds hx)) two_le

private theorem inv_d (ha : InvariantForm S.Γ a) : InvariantForm S.Γ (extDeriv a) :=
  ⟨dsmooth ha.1, fun U f hf x hx => by
    rw [← pull_d ha.1 hf hx]
    exact (Filter.eventuallyEq_of_mem (hf.1.mem_nhds hx) (ha.2 U f hf)).extDeriv_eq⟩

private theorem inv_hd {c : Form 1} (hc : InvariantForm S.Γ c) :
    InvariantForm S.Γ (dual S (extDeriv c)) :=
  have h := inv_d hc
  ⟨S.smoothJ.clm_apply h.1, fun U f hf x hx =>
    (S.natural U f hf x hx _).trans (congrArg _ (h.2 U f hf x hx))⟩

private noncomputable def d (S : Space) (n : ℕ) : V S n →ₗ[ℝ] Form (n + 1) where
  toFun a := extDeriv a.1
  map_add' a b := dadd a.2.1 b.2.1
  map_smul' r a := funext fun _ => extDeriv_smul r a.1

private noncomputable def H (S : Space) : V S 1 →ₗ[ℝ] V S 2 :=
  ((LinearMap.pi fun x => (S.J x).toLinearMap ∘ₗ LinearMap.proj x) ∘ₗ d S 1).codRestrict _
    fun c => inv_hd c.2

private theorem dual_zero (S : Space) : dual S 0 = 0 := funext fun x => map_zero (S.J x)

private theorem dsum {a c : Form 1} (ha : InvariantForm S.Γ a) (hc : InvariantForm S.Γ c) :
    extDeriv (extDeriv a + dual S (extDeriv c)) = extDeriv (dual S (extDeriv c)) := by
  rw [dadd (dsmooth ha.1) (inv_hd hc).1, dd ha.1, zero_add]

private theorem separate (P : Submodule ℝ (Form 2)) {b : Form 2} (hb : b ∉ P) :
    ∃ L : Form 2 →ₗ[ℝ] ℝ, (∀ a ∈ P, L a = 0) ∧ L b ≠ 0 := by
  obtain ⟨L, hn, hm⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
  exact ⟨L, fun a ha => LinearMap.le_ker_iff_map.mpr hm ha, hn⟩

private theorem decom_iff (S : Space) : Decomposition S ↔ Sources S ∧ Detects S := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨f, hf, rfl⟩
      obtain ⟨a, c, ha, hc, he⟩ := h f hf
      exact ⟨c, hc, by rw [he, dsum ha hc]⟩
    · rintro L hL ⟨b, hb, hdb, hLb⟩
      obtain ⟨a, c, ha, hc, rfl⟩ := h b hb
      rw [dsum ha hc] at hdb
      rw [map_add, hL a ha, zero_add] at hLb
      exact ⟨c, hc, hdb, hLb⟩
  · rintro ⟨hs, ht⟩ f hf
    obtain ⟨c, hc, he⟩ := hs _ ⟨f, hf, rfl⟩
    have hm : f - dual S (extDeriv c) ∈ LinearMap.range (d S 1) ⊔
        (LinearMap.ker (d S 2 ∘ₗ H S)).map ((V S 2).subtype ∘ₗ H S) := by
      by_contra hn
      obtain ⟨L, hL, hLb⟩ := separate _ hn
      obtain ⟨e, he', hde, hLe⟩ := ht L
        (fun a ha => hL _ (Submodule.mem_sup_left ⟨⟨a, ha⟩, rfl⟩))
        ⟨_, (V S 2).sub_mem hf (inv_hd hc),
          ((d S 2).map_sub (⟨f, hf⟩ : V S 2) ⟨_, inv_hd hc⟩).trans (sub_eq_zero.mpr he.symm), hLb⟩
      exact hLe (hL _ (Submodule.mem_sup_right ⟨⟨e, he'⟩, hde, rfl⟩))
    obtain ⟨_, ⟨⟨a, ha⟩, rfl⟩, _, ⟨⟨e, he'⟩, _, rfl⟩, hbe⟩ := Submodule.mem_sup.mp hm
    refine ⟨a, e + c, ha, (V S 1).add_mem he' hc, ?_⟩
    rw [eq_comm, ← sub_add_cancel f (dual S (extDeriv c)), ← hbe, add_assoc]
    exact congrArg (_ + ·) (congrArg Subtype.val ((H S).map_add (⟨e, he'⟩ : V S 1) ⟨c, hc⟩))

private theorem unique_iff (S : Space) (P : Form 0 → Prop) : UniqueMod S P ↔
    (∀ a : Form 1, InvariantForm S.Γ a → extDeriv a = 0 → Gauge P a) ∧ Separated S := by
  have z : extDeriv (0 : Form 1) = 0 := map_zero (d S 1)
  have o := (V S 1).zero_mem
  constructor
  · intro h
    refine ⟨fun a ha hda => ?_, fun c hc hdc hn => ?_⟩
    · simpa using (h a 0 0 0 ha o o o (by rw [hda, z])).1
    · have hm : dual S (extDeriv c) ∉ LinearMap.range (d S 1) := by
        rintro ⟨⟨a, ha⟩, he⟩
        obtain ⟨_, φ, hφ, _, hφc⟩ := h 0 c a 0 o hc ha o
          (by rw [z, dual_zero, zero_add, add_zero]; exact he.symm)
        rw [sub_zero] at hφc
        exact hn (hφc ▸ dd hφ)
      obtain ⟨L, hL, hne⟩ := separate _ hm
      exact ⟨L, fun a ha => hL _ ⟨⟨a, ha⟩, rfl⟩, hne⟩
  · rintro ⟨hg, hs⟩ a c b e ha hc hb he h
    have ha' := (V S 1).sub_mem ha hb
    have hc' := (V S 1).sub_mem hc he
    have hr : extDeriv (a - b) + dual S (extDeriv (c - e)) = 0 :=
      (((d S 1).coprod ((V S 2).subtype ∘ₗ H S)).map_sub ((⟨a, ha⟩ : V S 1), (⟨c, hc⟩ : V S 1))
        (⟨b, hb⟩, ⟨e, he⟩)).trans (sub_eq_zero.mpr h)
    have hc0 : extDeriv (c - e) = 0 := by
      by_contra hn
      obtain ⟨L, hp, hne⟩ := hs _ hc' (by rw [← dsum ha' hc', hr]; exact map_zero (d S 2)) hn
      apply hne
      rw [eq_neg_of_add_eq_zero_right hr, map_neg, hp _ ha', neg_zero]
    rw [hc0, dual_zero, add_zero] at hr
    exact ⟨hg _ ha' hr, hg _ hc' hc0⟩

private theorem pull_zero (φ : Form 0) (f : E → E) :
    (fun y => (φ (f y)).compContinuousLinearMap (fderiv ℝ f y)) = φ ∘ f :=
  funext fun y => ext fun _ => congrArg (φ (f y)) (Subsingleton.elim _ _)

private theorem shift_iff (S : Space) {φ : Form 0} (hφ : ContDiff ℝ ∞ φ) :
    InvariantForm S.Γ (extDeriv φ) ↔ Shifts S φ := by
  constructor
  · intro h U f hf
    have hd : DifferentiableOn ℝ (φ ∘ f) U :=
      (hφ.comp_contDiffOn hf.2.1).differentiableOn (by simp)
    have hp := hφ.differentiable (by simp)
    obtain ⟨c, hc⟩ := hf.1.exists_is_const_of_fderiv_eq_zero (f := φ ∘ f - φ) hf.2.2.1
      (hd.sub hp.differentiableOn) fun x hx => by
        have hi := h.2 U f hf x hx
        rw [← pull_d hφ hf hx, pull_zero] at hi
        rw [fderiv_sub (hd.differentiableAt (hf.1.mem_nhds hx)) (hp x), Pi.zero_apply, sub_eq_zero]
        ext v w
        have k (g : Form 0) : extDeriv g x (fun _ => v) = fderiv ℝ g x v w := by
          simp [extDeriv, alternatizeUncurryFin_apply]
          exact congrArg _ (Subsingleton.elim _ _)
        rw [← k, ← k, hi]
    exact ⟨c, fun x hx => sub_eq_iff_eq_add'.mp (hc x hx)⟩
  · refine fun h => ⟨dsmooth hφ, fun U f hf x hx => ?_⟩
    obtain ⟨c, hc⟩ := h U f hf
    rw [← pull_d hφ hf hx, pull_zero, (Filter.eventuallyEq_of_mem (hf.1.mem_nhds hx) hc).extDeriv_eq]
    simp [extDeriv]

private theorem gauge_fix (S : Space) : GaugeFixing S := by
  intro b φ hφ hb
  have hiff : ∀ ψ : Form 0, ContDiff ℝ ∞ ψ →
      (InvariantForm S.Γ (b + extDeriv ψ) ↔ Shifts S (ψ - φ)) := by
    intro ψ hψ
    rw [← shift_iff S (φ := ψ - φ) (hψ.sub hφ), show b + extDeriv ψ = b + extDeriv φ + extDeriv (ψ - φ) by
      rw [add_assoc, add_comm (extDeriv φ), ← dadd (a := ψ - φ) (hψ.sub hφ) hφ, sub_add_cancel]]
    exact (V S 1).add_mem_iff_right hb
  refine ⟨hiff, fun h χ hχ hs => ?_, fun h ψ hψ hh => h _ (hψ.sub hφ) ((hiff _ hψ).mp hh)⟩
  simpa using h (χ + φ) (hχ.add hφ) ((hiff (χ + φ) (hχ.add hφ)).mpr (by simpa using hs))

private theorem determined (S : Space) (p : E) (hp : Determines S p)
    (hex : ∃ f : Form 2, InvariantForm S.Γ f ∧ f ≠ 0) :
    Decomposition S ↔ ∃ a : Form 1, InvariantForm S.Γ a ∧ extDeriv a ≠ 0 := by
  constructor
  · intro h
    obtain ⟨f, hf, hn⟩ := hex
    obtain ⟨a, c, ha, hc, he⟩ := h f hf
    by_cases hz : extDeriv a = 0
    · exact ⟨c, hc, fun hz' => hn (by rw [he, hz, hz', dual_zero, add_zero])⟩
    · exact ⟨a, ha, hz⟩
  · rintro ⟨a, ha, hn⟩ f hf
    let u := component S.e p (extDeriv a p) 0 1
    let v := component S.e p (extDeriv a p) 2 3
    let x := component S.e p (f p) 0 1
    let y := component S.e p (f p) 2 3
    have hden : u^2 + v^2 ≠ 0 := fun h => hn <| hp _ (inv_d ha)
      (show u = 0 by nlinarith [sq_nonneg v]) (show v = 0 by nlinarith [sq_nonneg u])
    let r := (x*u + y*v) / (u^2 + v^2)
    let s := (x*v - y*u) / (u^2 + v^2)
    refine ⟨r • a, s • a, (V S 1).smul_mem r ha, (V S 1).smul_mem s ha, ?_⟩
    rw [show extDeriv (r • a) = r • extDeriv a from (d S 1).map_smul r ⟨a, ha⟩,
      show dual S (extDeriv (s • a)) = s • dual S (extDeriv a) from
        congrArg Subtype.val ((H S).map_smul s ⟨a, ha⟩)]
    refine sub_eq_zero.mp (hp _ ((V S 2).sub_mem hf ((V S 2).add_mem
      ((V S 2).smul_mem r (inv_d ha)) ((V S 2).smul_mem s (inv_hd ha)))) ?_ ?_)
    · refine (congrArg (fun t => x - (r * u + s * t)) (S.hodge p _).1).trans ?_
      change x - (r * u + s * v) = 0
      dsimp [r, s]
      field_simp
      ring
    · refine (congrArg (fun t => y - (r * v + s * t)) (S.hodge p _).2.1).trans ?_
      change y - (r * v + s * -u) = 0
      dsimp [r, s]
      field_simp
      ring

theorem OMA.solution : type_of% @OMA.S_mo_507295_c2.main := by
  exact fun S => ⟨decom_iff S, unique_iff S, gauge_fix S, determined S⟩

end
