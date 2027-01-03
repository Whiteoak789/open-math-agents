import OMAReductions.R_half_connected_spanning_subgraphs_R2_H2_R1

-- Credit: @djinyus
-- Source: https://mathoverflow.net/questions/516850
/-
For each partition, label its blocks by their least elements.
Every labeling inducing the partition amounts to an injection
from these representatives into Fin n. If there are k blocks,
the weight (n-k)! completes the falling factorial to n!.
-/

open Finset
open scoped Classical

private theorem fiber {n : ℕ} (c : Fin n → Fin n) (fix : ∀ x, c (c x) = c x) :
    (univ.filter fun d : Fin n → Fin n => ∀ x y, c x = c y ↔ d x = d y).card =
      n.descFactorial (univ.image c).card := by
  let A := univ.image c
  have fixed (i : ↥A) : c i = i := by
    obtain ⟨x, _, hx⟩ := mem_image.mp i.property
    rw [← hx, fix]
  let lift := fun x => (⟨c x, mem_image_of_mem c (mem_univ x)⟩ : ↥A)
  have he (x y) : lift x = lift y ↔ c x = c y := Subtype.ext_iff
  have count : (univ : Finset (↥A ↪ Fin n)).card = n.descFactorial A.card := by
    simp [Fintype.card_embedding_eq]
  rw [← count]
  symm
  refine card_bij (fun e _ x => e (lift x)) ?_ ?_ ?_
  · intro e _
    exact mem_filter.mpr ⟨mem_univ _, fun x y => ((e.injective.eq_iff).trans (he x y)).symm⟩
  · intro e _ g _ h
    apply Function.Embedding.ext
    intro i
    have hi : lift i = i := Subtype.ext (fixed i)
    simpa only [hi] using congrFun h i.val
  · intro d hd
    have eq := (mem_filter.mp hd).2
    have inj : Function.Injective (fun i : ↥A => d i) := by
      intro i j h
      exact Subtype.ext ((fixed i).symm.trans (((eq i j).mpr h).trans (fixed j)))
    exact ⟨⟨_, inj⟩, mem_univ _, funext fun x => (eq (c x) x).mp (fix x)⟩

theorem OMA.solution : OMA.R_half_connected_spanning_subgraphs_R2_H2_R1.H1 := by
  unfold OMA.R_half_connected_spanning_subgraphs_R2_H2_R1.H1
  intro n f inv
  let reps := (univ : Finset (Fin n → Fin n)).filter fun c =>
    ∀ x, c (c x) = c x ∧ ∀ y, c y = c x → c x ≤ y
  let D := fun (d : Fin n → Fin n) (x : Fin n) => univ.filter fun y => d y = d x
  have ne (d x) : (D d x).Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  let r := fun d x => (D d x).min' (ne d x)
  have hr (d : Fin n → Fin n) (x) : d (r d x) = d x := (mem_filter.mp (min'_mem (D d x) (ne d x))).2
  have le (d : Fin n → Fin n) (x y) (h : d y = d x) : r d x ≤ y := min'_le _ y (mem_filter.mpr ⟨mem_univ _, h⟩)
  have eq (d x y) : r d x = r d y ↔ d x = d y := by
    constructor
    · intro h
      exact (hr d x).symm.trans ((congrArg d h).trans (hr d y))
    · intro h
      exact le_antisymm (le d x _ ((hr d y).trans h.symm)) (le d y _ ((hr d x).trans h))
  have maps (d) (_ : d ∈ univ) : r d ∈ reps := by
    refine mem_filter.mpr ⟨mem_univ _, fun x => ⟨(eq d _ _).mpr (hr d x), ?_⟩⟩
    exact fun y hy => le d x y ((eq d y x).mp hy)
  dsimp only
  rw [← sum_fiberwise_of_maps_to maps, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have good := (mem_filter.mp hc).2
  have symm (d) : r d = c ↔ ∀ x y, c x = c y ↔ d x = d y := by
    constructor
    · rintro rfl
      exact eq d
    · intro h
      funext x
      exact le_antisymm (le d x _ ((h _ _).mp (good x).1))
        ((good x).2 _ ((h _ _).mpr (hr d x)))
  have ht : (univ.filter fun d => r d = c).card = n.descFactorial (univ.image c).card := by
    simp only [symm]
    exact fiber c fun x => (good x).1
  let g := fun d : Fin n → Fin n => ((n - (univ.image d).card).factorial : ℤ) * f d
  calc
    _ = ∑ _d ∈ univ.filter (fun d => r d = c), g c := by
      refine sum_congr rfl fun d hd => ?_
      have h := (symm d).mp (mem_filter.mp hd).2
      simp only [g, ← OMA.R_half_connected_spanning_subgraphs_R2_H2_R1.colors c d h, ← inv c d h]
    _ = _ := by
      have hle : (univ.image c).card ≤ n := card_image_le.trans (by simp)
      rw [sum_const, ht, nsmul_eq_mul]
      dsimp only [g]
      rw [← mul_assoc, mul_comm _ (↑(n - (univ.image c).card).factorial : ℤ),
        ← Nat.cast_mul, Nat.factorial_mul_descFactorial hle]
