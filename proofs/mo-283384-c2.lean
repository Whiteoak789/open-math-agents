import OMAStatements.S_mo_283384_c2
import Mathlib

namespace W4g283384
open OMA.S_mo_283384_c2

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- The `N`-part of an element for the section `s`. -/
def part (N : Subgroup G) [N.Normal] (s : G ⧸ N → G) (hs : ∀ q, (s q : G ⧸ N) = q) (g : G) : N :=
  ⟨g * (s (g : G ⧸ N))⁻¹, by
    rw [← QuotientGroup.eq_one_iff]
    simp [hs]⟩

theorem decomp (N : Subgroup G) [N.Normal] (s : G ⧸ N → G) (hs : ∀ q, (s q : G ⧸ N) = q) (g : G) :
    g = (part N s hs g : G) * s (g : G ⧸ N) := by simp [part]

theorem part_mul (N : Subgroup G) [N.Normal] (s : G ⧸ N → G) (hs : ∀ q, (s q : G ⧸ N) = q)
    (g h : G) : part N s hs (g * h) =
      part N s hs g * (conj N s g (part N s hs h) * factorSet N s hs g h) := by
  apply Subtype.ext
  simp [part, conj, factorSet, mul_assoc]

theorem part_coe (N : Subgroup G) [N.Normal] (s : G ⧸ N → G) (hs : ∀ q, (s q : G ⧸ N) = q)
    (n : N) : (part N s hs n : G) = n * (s 1)⁻¹ := by
  have : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
  simp [part, this]

end W4g283384

open W4g283384 OMA.S_mo_283384_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_283384_c2.main := by
  intro G A _ _ _ N _ s hs
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    refine ⟨fun n m => hf n m, fun q n => ?_, fun x y => ?_⟩
    · show f (conj N s q n) + (conj N s q n : G) • f (s q) = f (s q) + s q • f n
      rw [← hf, ← hf]
      congr 1
      simp [conj]
    · show f (factorSet N s hs x y) + (factorSet N s hs x y : G) • f (s (x * y)) =
        f (s x) + s x • f (s y)
      rw [← hf, ← hf]
      congr 1
      simp [factorSet]
  · intro α β h
    let f : G → A := fun g => α (part N s hs g) + (part N s hs g : G) • β g
    have hf : IsCocycle f := by
      intro g k
      have e1 := h.equivariant g (part N s hs k)
      have e2 := h.glue g k
      have hk := decomp N s hs g
      have hq : ((g * k : G) : G ⧸ N) = (g : G ⧸ N) * (k : G ⧸ N) := rfl
      show α (part N s hs (g * k)) + (part N s hs (g * k) : G) • β ((g * k : G) : G ⧸ N) =
        (α (part N s hs g) + (part N s hs g : G) • β g) +
          g • (α (part N s hs k) + (part N s hs k : G) • β k)
      rw [part_mul, h.cocycle, h.cocycle, hq]
      have e3 : g • (α (part N s hs k) + (part N s hs k : G) • β k) =
          (part N s hs g : G) • (s g • α (part N s hs k) +
            (conj N s g (part N s hs k) : G) • s g • β k) := by
        conv_lhs => rw [hk]
        simp only [smul_add, smul_smul, conj, mul_assoc, inv_mul_cancel, mul_one]
      have e4 : s (g : G ⧸ N) • α (part N s hs k) = α (conj N s g (part N s hs k)) +
          (conj N s g (part N s hs k) : G) • β g - β g := by rw [e1]; abel
      have e5 : s (g : G ⧸ N) • β (k : G ⧸ N) = α (factorSet N s hs g k) +
          (factorSet N s hs g k : G) • β ((g : G ⧸ N) * k) - β g := by rw [e2]; abel
      rw [e3, e4, e5]
      simp only [Subgroup.coe_mul, mul_smul, smul_add, smul_sub]
      abel
    have hα1 : α 1 = 0 := by simpa using h.cocycle 1 1
    have hfs : ∀ q, f (s q) = β q := by
      intro q
      have h1 : part N s hs (s q) = 1 := by
        apply Subtype.ext
        simp [part, hs]
      show α (part N s hs (s q)) + (part N s hs (s q) : G) • β (s q : G ⧸ N) = β q
      rw [h1, hs, hα1]; simp
    have hfn : ∀ n : N, f n = α n := by
      intro n
      have h1 : ((n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
      -- the representative of the trivial coset lies in `N`
      have hmem : s 1 ∈ N := (QuotientGroup.eq_one_iff _).1 (hs 1)
      have hc : factorSet N s hs 1 1 = ⟨s 1, hmem⟩ := by
        apply Subtype.ext; simp [factorSet]
      have h2 := h.glue 1 1
      rw [hc] at h2
      have h3 : α ⟨s 1, hmem⟩ = β 1 := by
        rw [one_mul] at h2
        exact add_right_cancel h2
      have h4 : n = part N s hs n * ⟨s 1, hmem⟩ := by
        apply Subtype.ext; simp [part_coe]
      show α (part N s hs n) + (part N s hs n : G) • β ((n : G) : G ⧸ N) = α n
      conv_rhs => rw [h4, h.cocycle, h3]
      rw [h1]
    refine ⟨f, ⟨hf, hfn, hfs⟩, ?_⟩
    rintro f' ⟨h1, h2, h3⟩
    funext g
    rw [decomp N s hs g, h1, hf, h2, h3, hfn, hfs]
  · intro f hf a
    refine ⟨fun h => ⟨fun n => h n, fun q => h _⟩, ?_⟩
    rintro ⟨h1, h2⟩ g
    rw [decomp N s hs g, hf, h1, h2, mul_smul, smul_sub]
    abel
