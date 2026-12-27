import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1

-- Step mo-500472.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction mo-500472.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1.R1
-- Credit: @Whiteoak789

open Polynomial

theorem OMA.solution :
    OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro F E _ _ _ f d r s hf hr hs hr_spl hs_spl hdvd hcop
  have hinj : Function.Injective (algebraMap F E) := RingHom.injective _
  have hr_deg : 0 < (r.map (algebraMap F E)).natDegree := by
    rwa [natDegree_map_eq_of_injective hinj]
  have hr_card : 0 < (r.map (algebraMap F E)).roots.card := by
    rw [← hr_spl.natDegree_eq_card_roots]; exact hr_deg
  obtain ⟨a, ha_root⟩ := Multiset.card_pos_iff_exists_mem.mp hr_card
  have ha_eval : aeval a r = 0 := by
    have h0 : r.map (algebraMap F E) ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hr_deg; exact lt_irrefl 0 hr_deg
    have := (mem_roots h0).mp ha_root
    rwa [IsRoot.def, eval_map, ← aeval_def] at this
  have hd_ne : aeval a d ≠ 0 := by
    rcases hcop with ⟨u, v, huv⟩
    intro hd0
    have h1 := congrArg (aeval a) huv
    simp [ha_eval, hd0] at h1
  let φ : F[X] →+* E := (aeval a).toRingHom
  have hres0 : φ (f.resultant (s.map C)) = 0 := by
    rcases hdvd with ⟨q, hq⟩
    have : aeval a (f.resultant (s.map C)) = 0 := by rw [hq, map_mul, ha_eval, zero_mul]
    exact this
  have hsmap : (s.map C).map φ = s.map (algebraMap F E) := by
    rw [Polynomial.map_map]
    congr 1
    ext x
    simp [φ, AlgHom.toRingHom_eq_coe, aeval_C]
  have hs_deg : (s.map (algebraMap F E)).natDegree = (s.map C).natDegree := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective C_injective]
  have hmap_res : resultant (f.map φ) (s.map (algebraMap F E)) f.natDegree
      (s.map (algebraMap F E)).natDegree = 0 := by
    rw [hs_deg, ← hsmap, resultant_map_map]
    exact hres0
  have hcomm : resultant (s.map (algebraMap F E)) (f.map φ)
      (s.map (algebraMap F E)).natDegree f.natDegree = 0 := by
    rw [resultant_comm] at hmap_res
    rcases mul_eq_zero.mp hmap_res with hpow | hres
    · exact absurd hpow (pow_ne_zero _ (by norm_num))
    · exact hres
  have hprod := resultant_eq_prod_eval (s.map (algebraMap F E)) (f.map φ) f.natDegree
    natDegree_map_le hs_spl
  rw [hcomm, (hs.map (algebraMap F E)).leadingCoeff, one_pow, one_mul] at hprod
  have hmem : (0 : E) ∈ (s.map (algebraMap F E)).roots.map (f.map φ).eval :=
    Multiset.prod_eq_zero_iff.mp hprod.symm
  rcases Multiset.mem_map.mp hmem with ⟨z, _, hz⟩
  refine ⟨a, z, hd_ne, ?_⟩
  rwa [eval_map] at hz
