import OMAReductions.R_arxiv_2408_09654_c2_R1_H1_R1

-- Credit: @JJYYY-JJY
open OMA.S_arxiv_2408_09654_c2 Matroid Polynomial

namespace SmallGround
open scoped Classical
variable {α : Type} [Fintype α] {M : Matroid α} {x y : α}

omit [Fintype α] in
private lemma zeroRank (h : M.E = ∅) : rank M = 0 := by
  simp [rank, ← M.eRk_ground, h]

private lemma emptyChar (h : M.E = ∅) : characteristic M = 1 := by
  classical
  simp [characteristic, ground, h, zeroRank h, monomial_zero_left]

private lemma contractTop (M : Matroid α) : kazhdanLusztig (M ／ M.E) = 1 := by
  rw [kazhdanLusztig, zeroRank (by simp), kazhdanLusztigAux]

private lemma emptyValue (h : M.E = ∅) : microlocalMultiplicity M = 1 := by
  classical
  have hf : M.IsFlat ∅ := h ▸ M.ground_isFlat
  simp [microlocalMultiplicity, flats, ground, Finset.filter_singleton, hf, h, zeroRank h,
    emptyChar (M := emptyOn α) rfl, kazhdanLusztig, kazhdanLusztigAux]

private lemma oneKL {s : Finset α} (hs : s.Nonempty) (he : (s : Set α) = M.E)
    (hr : rank M = 1) (hf : flats M = {∅, s}) (hc : characteristic M = X - 1) :
    kazhdanLusztigAux 1 M = 1 := by
  classical
  simp [kazhdanLusztigAux, hr, hf, Finset.filter_insert, Finset.filter_singleton, hs, he, hc, coeff_sub,
    coeff_one, monomial_zero_left]

private lemma oneValue {s : Finset α} (hs : s.Nonempty) (he : (s : Set α) = M.E)
    (hr : rank M = 1) (hf : flats M = {∅, s}) (hc : characteristic M = X - 1) :
    microlocalMultiplicity M = 0 := by
  classical
  have hk : kazhdanLusztig M = 1 := by rw [kazhdanLusztig, hr, oneKL hs he hr hf hc]
  have hr' : M.eRank.toNat = 1 := hr
  norm_num [microlocalMultiplicity, hf, hs.ne_empty.symm, he, hr, hr', hk, hc,
    contractTop, emptyChar (M := emptyOn α) rfl, eval₂_sub]

private lemma singletonData (he : M.E = {x}) (hi : M.Indep {x}) :
    rank M = 1 ∧ flats M = {∅, {x}} ∧ characteristic M = X - 1 := by
  classical
  have hg : ground M = {x} := by ext; simp [ground, he]
  have hr : rank M = 1 := by simp [rank, ← M.eRk_ground, he, hi.eRk_eq_encard]
  have h0 : M.IsFlat ∅ := by
    have hfree := ground_indep_iff_eq_freeOn.mp (show M.Indep M.E by rwa [he])
    rw [isFlat_iff_closure_eq, hfree, freeOn_closure_eq, Set.empty_inter]
  have h1 : M.IsFlat {x} := he ▸ M.ground_isFlat
  have hp : (ground M).powerset = {∅, {x}} := by
    rw [hg, show ({x} : Finset α) = insert x ∅ from rfl, Finset.powerset_insert]; simp
  refine ⟨hr, ?_, ?_⟩
  · simp [flats, hp, Finset.filter_insert, Finset.filter_singleton, h0, h1]
  · simp [characteristic, hp, hr, hi.eRk_eq_encard, monomial_one_right_eq_X_pow,
      sub_eq_add_neg]

private lemma singletonKL (he : M.E = {x}) (hi : M.Indep {x}) :
    kazhdanLusztigAux 1 M = 1 ∧ kazhdanLusztig M = 1 := by
  obtain ⟨hr, hf, hc⟩ := singletonData he hi
  have hk := oneKL (Finset.singleton_nonempty x) (by simpa using he.symm) hr hf hc
  exact ⟨hk, by rwa [kazhdanLusztig, hr]⟩

private lemma afterOne (he : M.E = {x, y}) (hne : x ≠ y) (ix : M.Indep {x})
    (hi : M.Indep M.E) :
    kazhdanLusztigAux 1 (M ／ {x}) = 1 ∧ kazhdanLusztig (M ／ {x}) = 1 := by
  have hg : (M ／ {x}).E = {y} := by ext; simp [he]; grind
  apply singletonKL hg
  rw [ix.contract_indep_iff]
  exact ⟨by simp [hne.symm], by rwa [Set.singleton_union, Set.pair_comm, ← he]⟩

private lemma pairValue [M.Loopless] (he : M.E = {x, y}) (hne : x ≠ y) :
    microlocalMultiplicity M = 0 := by
  have hx : x ∈ M.E := by simp [he]
  have hy : y ∈ M.E := by simp [he]
  have ix := (loopless_iff_forall_isNonloop.mp ‹M.Loopless› x hx).indep
  have iy := (loopless_iff_forall_isNonloop.mp ‹M.Loopless› y hy).indep
  have rx := eRk_singleton_eq hx
  have ry := eRk_singleton_eq hy
  have hg : ground M = {x, y} := by ext; simp [ground, he]
  have hp : (ground M).powerset = {∅, {x}, {y}, {x, y}} := by
    rw [hg, Finset.powerset_insert, show ({y} : Finset α) = insert y ∅ from rfl,
      Finset.powerset_insert]
    ext; simp; tauto
  have nx : ({x} : Finset α) ≠ {x, y} := by
    intro h; have : y ∈ ({x} : Finset α) := by rw [h]; simp
    simp [hne.symm] at this
  have ny : ({y} : Finset α) ≠ {x, y} := by
    intro h; have : x ∈ ({y} : Finset α) := by rw [h]; simp
    simp [hne] at this
  have hn : (∅ : Finset α) ∉ ({ {x}, {y}, {x, y} } : Finset (Finset α)) := by
    have hz : (∅ : Finset α) ≠ {x, y} := (Finset.insert_ne_empty x {y}).symm
    simp [hz]
  have f0 : M.IsFlat ∅ := by simp [isFlat_iff_closure_eq, closure_empty]
  have ft : M.IsFlat {x, y} := he ▸ M.ground_isFlat
  have rt : (M.eRk {x, y}).toNat = rank M := by rw [← he, eRk_ground, rank]
  have ct : M ↾ {x, y} = M := by rw [← he, restrict_ground_eq_self]
  have kt : kazhdanLusztig (M ／ {x, y}) = 1 := by rw [← he, contractTop]
  by_cases hi : M.Indep M.E
  · have hr : rank M = 2 := by
      rw [rank, ← M.eRk_ground, hi.eRk_eq_encard, he, Set.encard_pair hne]; rfl
    have fx : M.IsFlat {x} := by
      rw [isFlat_iff_closure_eq, ground_indep_iff_eq_freeOn.mp hi, freeOn_closure_eq]
      exact Set.inter_eq_self_of_subset_left ix.subset_ground
    have fy : M.IsFlat {y} := by
      rw [isFlat_iff_closure_eq, ground_indep_iff_eq_freeOn.mp hi, freeOn_closure_eq]
      exact Set.inter_eq_self_of_subset_left iy.subset_ground
    have hf : flats M = {∅, {x}, {y}, {x, y}} := by
      simp [flats, hp, Finset.filter_insert, Finset.filter_singleton, f0, fx, fy, ft]
    have hc : characteristic M = X ^ 2 - X - X + 1 := by
      rw [characteristic, hp, Finset.sum_insert hn]
      simp [hne, nx, ny, rx, ry, rt, hr, monomial_one_right_eq_X_pow]
      ring
    have cx := (singletonData (M := M ↾ {x}) rfl (ix.indep_restrict_of_subset Set.Subset.rfl)).2.2
    have cy := (singletonData (M := M ↾ {y}) rfl (iy.indep_restrict_of_subset Set.Subset.rfl)).2.2
    obtain ⟨kax, kx⟩ := afterOne he hne ix hi
    obtain ⟨kay, ky⟩ := afterOne (he.trans (Set.pair_comm x y)) hne.symm iy hi
    have kat : kazhdanLusztigAux 1 (M ／ {x, y}) = 1 := by
      rw [← he, kazhdanLusztigAux, zeroRank (by simp)]; simp
    have hk : kazhdanLusztig M = 1 := by
      rw [kazhdanLusztig, hr, kazhdanLusztigAux]
      norm_num [hr, hf, Finset.filter_insert, Finset.filter_singleton, hne, nx, ny, ct,
        cx, cy, hc, kax, kay, kat, coeff_add, coeff_sub, coeff_X_pow, coeff_one, monomial_zero_left]
    rw [microlocalMultiplicity, hf, Finset.sum_insert hn]
    norm_num [hr, hne, nx, ny, ct, cx, cy, hc, kx, ky, kt,
      hk, rx, ry, rt, emptyChar (M := emptyOn α) rfl, eval₂_sub, eval₂_add, eval₂_pow]
  · have dep : ¬ M.Indep {x, y} := he ▸ hi
    have yx : y ∈ M.closure {x} := by
      by_contra h
      exact dep (Set.pair_comm y x ▸ (ix.insert_indep_iff_of_notMem (by simpa using hne.symm)).mpr ⟨hy, h⟩)
    have xy : x ∈ M.closure {y} := by
      by_contra h
      exact dep ((iy.insert_indep_iff_of_notMem (by simpa using hne)).mpr ⟨hx, h⟩)
    have fx : ¬ M.IsFlat {x} := fun h => hne.symm (by simpa [h.closure] using yx)
    have fy : ¬ M.IsFlat {y} := fun h => hne (by simpa [h.closure] using xy)
    have hs : M.closure {y} = M.E := by
      refine Set.Subset.antisymm (M.closure_subset_ground _) ?_
      rw [he]; exact Set.insert_subset xy (M.subset_closure _ iy.subset_ground)
    have hr : rank M = 1 := by rw [rank, ← M.eRk_ground, ← hs, eRk_closure_eq, ry]; rfl
    have hf : flats M = {∅, {x, y}} := by
      simp [flats, hp, Finset.filter_insert, Finset.filter_singleton, f0, fx, fy, ft]
    have hc : characteristic M = X - 1 := by
      rw [characteristic, hp, Finset.sum_insert hn]
      simp [hne, nx, ny, rx, ry, rt, hr, monomial_one_right_eq_X_pow]
      ring
    exact oneValue (s := {x, y}) (by simp) (by simp [he]) hr hf hc

end SmallGround

open SmallGround

theorem OMA.solution : OMA.R_arxiv_2408_09654_c2_R1_H1_R1.H1 := by
  intro n M _ hn hl
  have hcard : M.E.ncard ≤ 2 := (M.E.ncard_le_card).trans (by simpa using hn)
  rcases (show M.E.ncard = 0 ∨ M.E.ncard = 1 ∨ M.E.ncard = 2 by omega) with h | h | h
  · have he := (Set.ncard_eq_zero (s := M.E)).mp h
    rw [emptyValue he]
    have hncol : ¬ ∃ x, M.IsColoop x := by
      rintro ⟨x, hx⟩
      simpa [he] using hx.mem_ground
    simp [hncol]
  · obtain ⟨x, he⟩ := Set.ncard_eq_one.mp h
    have hx : x ∈ M.E := by simp [he]
    have hi := (loopless_iff_forall_isNonloop.mp hl x hx).indep
    obtain ⟨hr, hf, hc⟩ := singletonData he hi
    rw [oneValue (Finset.singleton_nonempty x) (by simpa using he.symm) hr hf hc]
    refine ⟨le_rfl, fun _ => iff_of_true rfl ⟨x, isColoop_iff_forall_mem_isBase.mpr ?_⟩⟩
    intro B hB
    rwa [hB.eq_of_subset_indep (show M.Indep M.E by rwa [he]) hB.subset_ground]
  · obtain ⟨x, y, hxy, he⟩ := Set.ncard_eq_two.mp h
    rw [pairValue he hxy]
    have hx : x ∈ M.E := by simp [he]
    refine ⟨le_rfl, fun hs => iff_of_true rfl ⟨x, isColoop_iff_forall_mem_isBase.mpr ?_⟩⟩
    have hi : M.Indep M.E := by rw [he]; exact hs x y hx (by simp [he]) hxy
    intro B hB
    rwa [hB.eq_of_subset_indep hi hB.subset_ground]
