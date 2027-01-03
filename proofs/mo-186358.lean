import OMAStatements.S_mo_186358
open OMA.S_mo_186358 Ideal.Quotient
open scoped Pointwise

private lemma nilq {R : Type*} [CommRing R] {X Y : Ideal R} (h : X ≤ Y) {r : ℕ} (hp : Y ^ r ≤ X) :
    (∀ z, factor h z = 0 → z ^ r = 0) ∧ ∀ {K : Type*} [CommRing K] [IsReduced K] (q : (R ⧸ X) →+* K), ∃ l : (R ⧸ Y) →+* K, l.comp (factor h) = q := by
  have N z (hz : factor h z = 0) : z ^ r = 0 := by
    obtain ⟨x, rfl⟩ := mk_surjective z
    rw [← map_pow, eq_zero_iff_mem]
    exact hp (Ideal.pow_mem_pow (eq_zero_iff_mem.1 hz) r)
  exact ⟨N, fun q => ⟨lift Y (q.comp (mk X)) fun _ hx => IsNilpotent.eq_zero ⟨r, by simpa using congrArg q (N _ (eq_zero_iff_mem.2 hx))⟩, by ext; rfl⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_186358.main := by
  intro A B _ _ I J f δ e he hf n
  have hA : I ^ (n + 1) ≤ I := Ideal.pow_le_self (by omega)
  have hB : pdFiltration δ (n + 1) ≤ J := Ideal.span_le.2 fun _ ⟨k, _, m, hx, hm, hw, hz⟩ =>
    hz ▸ Ideal.prod_mem J (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero fun h => by subst h; simp at hw⟩) (δ.dpow_mem (hm _).ne' (hx _))
  have hpow : J ^ (n + 1) ≤ pdFiltration δ (n + 1) := by
    rw [show J ^ (n + 1) = Ideal.span ((J : Set B) ^ (n + 1)) from Submodule.pow_eq_span_pow_set J (n + 1)]
    refine Ideal.span_le.2 fun _ hz => Ideal.subset_span <| let ⟨x, hx⟩ := Set.mem_pow.1 hz
      ⟨n + 1, fun i => x i, fun _ => 1, fun i => (x i).2, fun _ => Nat.zero_lt_one, by simp, by
        rw [← hx, List.prod_ofFn]; exact Finset.prod_congr rfl fun i _ => (δ.dpow_one (x i).2).symm⟩
  have hm : Ideal.map f (I ^ (n + 1)) ≤ pdFiltration δ (n + 1) := by rw [Ideal.map_pow]; exact (pow_le_pow_left' hf _).trans hpow
  let g := lift (I ^ (n + 1)) ((mk (pdFiltration δ (n + 1))).comp f) fun _ hx => eq_zero_iff_mem.2 (hm (Ideal.mem_map_of_mem f hx))
  have C y : factor hB (g y) = e (factor hA y) := by obtain ⟨y, rfl⟩ := mk_surjective y; exact (DFunLike.congr_fun he y).symm
  refine ⟨g, rfl, fun z => ?_, fun {K} _ _ => ⟨fun q₁ q₂ hq => ?_, fun q => ?_⟩⟩
  · obtain ⟨y, hy⟩ := mk_surjective (e.symm (factor hB z))
    refine ⟨_, (Polynomial.monic_X_sub_C (mk _ y)).pow (n + 1), ?_⟩
    rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
    exact (nilq.{_, 0} hB hpow).1 _ (by rw [map_sub, sub_eq_zero, C]; exact (e.apply_symm_apply _).symm.trans (congrArg e hy.symm))
  · obtain ⟨l₁, rfl⟩ := (nilq hB hpow).2 q₁; obtain ⟨l₂, rfl⟩ := (nilq hB hpow).2 q₂
    congr 1; ext z; obtain ⟨y, hy⟩ := mk_surjective (e.symm (mk J z)); simpa [C, hy] using DFunLike.congr_fun hq (mk _ y)
  · obtain ⟨l, rfl⟩ := (nilq hA le_rfl).2 q
    exact ⟨(l.comp e.symm.toRingHom).comp (factor hB), RingHom.ext fun z => by simp [C]⟩
