import OMAStatements.S_mo_338256_c2

open OMA.S_mo_338256_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338256_c2.main) := by
  intro h
  obtain ⟨W, hW⟩ := h {1, 3, 5} ⟨1, by simp⟩
    (fun n hn => by simp at hn; omega)
    (fun a ha b hb => by
      simp at ha ⊢
      rcases ha with rfl | rfl | rfl
      · exact Or.inl (Nat.dvd_one.1 hb)
      · rcases (Nat.dvd_prime (by norm_num)).1 hb with h | h <;> simp [h]
      · rcases (Nat.dvd_prime (by norm_num)).1 hb with h | h <;> simp [h])
    (fun ⟨n, hn, hk⟩ => by have h3 := hk 3; have := Nat.pow_le_pow_left hn 3; simp at h3; omega)
  have norm {G : Type} [Group G] (p q : ℕ) [hp : Fact p.Prime] (hq : q.Prime)
      (hG : Nat.card G = p * q) (hpq : p ≠ q) (hmod : ¬ q ≡ 1 [MOD p]) :
      ∃ P : Subgroup G, P.Normal ∧ Nat.card P = p := by
    have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact mul_ne_zero hp.out.ne_zero hq.ne_zero)
    obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
    have hP : Nat.card P = p := by
      rw [P.card_eq_multiplicity, hG, Nat.factorization_mul hp.out.ne_zero hq.ne_zero]
      simp [hp.out.factorization, hq.factorization, hpq, hpq.symm]
    have hidx : (P : Subgroup G).index = q :=
      Nat.eq_of_mul_eq_mul_left hp.out.pos (by have := (P : Subgroup G).card_mul_index; rwa [hG, hP] at this)
    have hone : Nat.card (Sylow p G) = 1 :=
      ((Nat.dvd_prime hq).1 (hidx ▸ P.card_dvd_index)).resolve_right fun e => hmod (e ▸ card_sylow_modEq_one p G)
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 hone).1
    exact ⟨P, P.normal_of_subsingleton, hP⟩
  have lift {G : Type} [Group G] (P : Subgroup G) [P.Normal] (hI : InVariety W (G ⧸ P))
      {w : FreeGroup ℕ} (hw : w ∈ W) (f : ℕ → G) : FreeGroup.lift f w ∈ P := by
    rw [← QuotientGroup.eq_one_iff]
    have h1 := hI w hw fun i => (f i : G ⧸ P)
    have h2 : (QuotientGroup.mk' P).comp (FreeGroup.lift f) = FreeGroup.lift fun i => (f i : G ⧸ P) := by ext; simp
    rwa [← h2] at h1
  have h3 : 3 ∈ orderSet W := by rw [← hW]; simp
  have h5 : 5 ∈ orderSet W := by rw [← hW]; simp
  have h15 : 15 ∈ orderSet W := ⟨by norm_num, fun G _ hG w hw f => by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    obtain ⟨P, _, hP⟩ := norm (G := G) 3 5 (by norm_num) (by rw [hG]) (by norm_num) (by decide)
    obtain ⟨Q, _, hQ⟩ := norm (G := G) 5 3 (by norm_num) (by rw [hG]) (by norm_num) (by decide)
    have cq (H : Subgroup G) p q (hp : 0 < p) (hH : Nat.card H = p) (hG' : Nat.card G = p * q) :
        Nat.card (G ⧸ H) = q := Nat.eq_of_mul_eq_mul_left hp (by have := H.card_mul_index; rwa [hG', hH] at this)
    have hmem : FreeGroup.lift f w ∈ P ⊓ Q :=
      ⟨lift P (h5.2 _ (cq P 3 5 (by norm_num) hP hG)) hw f,
       lift Q (h3.2 _ (cq Q 5 3 (by norm_num) hQ hG)) hw f⟩
    rw [Subgroup.inf_eq_bot_of_coprime (by rw [hP, hQ]; norm_num), Subgroup.mem_bot] at hmem
    exact hmem⟩
  rw [← hW] at h15; simp at h15
