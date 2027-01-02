import OMAStatements.S_arxiv_1810_00022_c2
import Mathlib

namespace C2Nb1810

open MvPolynomial
open OMA.S_arxiv_1810_00022_c2

private lemma comp_int {N M : ℕ} (f : ZMod N →+* ZMod M) :
    f.comp (Int.castRingHom (ZMod N)) = Int.castRingHom (ZMod M) :=
  Subsingleton.elim _ _

private lemma nb_map {N M : ℕ} (f : ZMod N →+* ZMod M) (Φ : MvPolynomial (Fin 2) ℤ)
    (j j' : ZMod N) :
    f (eval₂ (Int.castRingHom (ZMod N)) ![j, j'] Φ)
      = eval₂ (Int.castRingHom (ZMod M)) ![f j, f j'] Φ := by
  have hg : (fun i => f (![j, j'] i)) = ![f j, f j'] := by
    funext i; fin_cases i <;> simp
  rw [hom_eval₂, comp_int, hg]

private lemma red_bij {m n : ℕ} (h : m.Coprime n) :
    Function.Bijective (fun x : ZMod (m * n) => (redFst m n x, redSnd m n x)) := by
  have he : ∀ x : ZMod (m * n), (redFst m n x, redSnd m n x) = ZMod.chineseRemainder h x := by
    intro x
    have hh : ((redFst m n).prod (redSnd m n)) = ((ZMod.chineseRemainder h).toRingHom) :=
      RingHom.ext_zmod _ _
    exact congrFun (congrArg DFunLike.coe hh) x
  rw [funext he]
  exact (ZMod.chineseRemainder h).bijective


end C2Nb1810

open C2Nb1810 in
open MvPolynomial OMA.S_arxiv_1810_00022_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00022_c2.main := by
  intro Φ m n h
  have key : ∀ j j' : ZMod (m * n),
      Nb Φ (m * n) j j' ↔
        Nb Φ m (redFst m n j) (redFst m n j') ∧ Nb Φ n (redSnd m n j) (redSnd m n j') := by
    intro j j'
    simp only [Nb]
    constructor
    · intro hj
      refine ⟨?_, ?_⟩
      · have h1 := congrArg (redFst m n) hj
        rwa [nb_map, map_zero] at h1
      · have h2 := congrArg (redSnd m n) hj
        rwa [nb_map, map_zero] at h2
    · rintro ⟨h1, h2⟩
      have h1' : redFst m n (eval₂ (Int.castRingHom (ZMod (m * n))) ![j, j'] Φ) = 0 := by
        rw [nb_map]; exact h1
      have h2' : redSnd m n (eval₂ (Int.castRingHom (ZMod (m * n))) ![j, j'] Φ) = 0 := by
        rw [nb_map]; exact h2
      refine (red_bij h).injective ?_
      simp only [h1', h2', map_zero]
  refine ⟨key, ?_⟩
  intro a a' b b' ha hb
  obtain ⟨x, hx⟩ := (red_bij h).surjective (a, b)
  obtain ⟨y, hy⟩ := (red_bij h).surjective (a', b')
  have hx1 : redFst m n x = a := congrArg Prod.fst hx
  have hx2 : redSnd m n x = b := congrArg Prod.snd hx
  have hy1 : redFst m n y = a' := congrArg Prod.fst hy
  have hy2 : redSnd m n y = b' := congrArg Prod.snd hy
  refine ⟨(x, y), ⟨?_, ⟨hx1, hy1⟩, hx2, hy2⟩, ?_⟩
  · rw [key, hx1, hx2, hy1, hy2]
    exact ⟨ha, hb⟩
  · rintro ⟨u, v⟩ ⟨-, ⟨hu1, hv1⟩, hu2, hv2⟩
    have hu : u = x := (red_bij h).injective (by simp only [hu1, hu2, hx1, hx2])
    have hv : v = y := (red_bij h).injective (by simp only [hv1, hv2, hy1, hy2])
    simp only [hu, hv]
