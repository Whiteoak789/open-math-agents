import OMAReductions.R_mo_289631_R1
import Mathlib

/-!
# The second homotopy group of a connected group without small subgroups is trivial

Target: `mo-289631.R1.H3`, a step of the reduction `reductions/mo-289631.R1.lean`.
Question: https://mathoverflow.net/questions/289631

**The result is known.** It is E. Cartan's theorem that `π₂` of a Lie group is trivial (La topologie des groupes
de Lie, 1936), stated for connected locally compact Hausdorff groups without small subgroups, which are the
connected Lie groups by Gleason's theorem. No novelty is claimed. The argument below avoids Morse theory and
the cohomology of Lie groups.

## Outline

1. Compact case (`Pi2.cpt_null`). Let `K` be a closed group of orthogonal matrices with Lie algebra `k`. The
   critical values of `exp : k → K` lie in countably many smooth images of dimension at most `dim k - 3`: an element
   where `exp` is critical is conjugate to a point of a wall in a maximal abelian subalgebra, and the centralizer of
   that wall is at least two dimensions larger than the subalgebra. A Lipschitz square in `K` can therefore be
   translated off the critical values, lifted through `exp`, and contracted by scaling the lift.
2. Cartan involution (`Pi2.cartan`). For a Lie product with nondegenerate Killing form, a vector of least norm in the
   closure of the orbit under matrices of determinant one has derivations closed under transposes. It lies in the
   same isomorphism class by rigidity, which follows from `H²(g, g) = 0`.
3. Polar decomposition (`Pi2.aut_null`) moves squares in `Aut(g)` into its compact part.
4. Semisimple groups (`Pi2.semi_null`): lift null-homotopies along the adjoint map, whose kernel is discrete.
5. Induction on the dimension (`Pi2.step`, `Pi2.main`): a degenerate Killing form gives an abelian ideal, hence
   a representation with a non-discrete kernel, unless the group is abelian. Both the quotient and the
   identity component of the kernel have smaller dimension.

The first section, which builds the exponential chart of a group without small subgroups, is copied from the proof of
Hilbert's fifth problem on main. That file lists the credits for its components.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5689aaf57a37c64dd652bbe466468de2c4d98cf9/proofs/Hilbert5.hilbert_fifth_problem.lean#L5226-L10118 (via LTS Wiki)
-- Changes: lemmas about analyticity of the product that are not needed here were left out.
section
section
open Topology
namespace HSFormal
def NoSmallSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ W ∈ 𝓝 (1 : G), ∀ S : Subgroup G, (S : Set G) ⊆ W → S = ⊥
end HSFormal
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
open scoped ContDiff
structure WeakGleasonNorm (G : Type*) [Group G] [TopologicalSpace G] where
  N : G → ℝ
  C : ℝ
  two_le_C : 2 ≤ C
  map_one : N 1 = 0
  map_inv : ∀ g, N g⁻¹ = N g
  mul_le : ∀ g h, N (g * h) ≤ N g + N h
  eq_one : ∀ g, N g = 0 → g = 1
  continuous : Continuous N
  small_subset : ∀ U ∈ 𝓝 (1 : G), ∃ r > 0, {g | N g < r} ⊆ U
  escape : ∀ (g : G) (n : ℕ), (n : ℝ) * N g ≤ C⁻¹ → (n : ℝ) * N g ≤ C * N (g ^ n)
structure GleasonNorm (G : Type*) [Group G] [TopologicalSpace G] extends WeakGleasonNorm G where
  commutator : ∀ g h, N g ≤ C⁻¹ → N h ≤ C⁻¹ → N (g⁻¹ * h⁻¹ * g * h) ≤ C * N g * N h
namespace WeakGleasonNorm
variable {G : Type*} [Group G] [TopologicalSpace G] (𝒩 : WeakGleasonNorm G)
theorem nonneg (g : G) : 0 ≤ 𝒩.N g := by
  have h := 𝒩.mul_le g g⁻¹
  rw [mul_inv_cancel, 𝒩.map_one, 𝒩.map_inv] at h
  linarith
theorem C_pos : 0 < 𝒩.C := by linarith [𝒩.two_le_C]
theorem one_le_C : 1 ≤ 𝒩.C := by linarith [𝒩.two_le_C]
theorem C_inv_pos : 0 < 𝒩.C⁻¹ := inv_pos.2 𝒩.C_pos
theorem C_inv_le_half : 𝒩.C⁻¹ ≤ 1 / 2 := by
  rw [one_div]; exact inv_anti₀ (by norm_num) 𝒩.two_le_C
theorem C_inv_le_one : 𝒩.C⁻¹ ≤ 1 := 𝒩.C_inv_le_half.trans (by norm_num)
@[simp] theorem N_one : 𝒩.N 1 = 0 := 𝒩.map_one
@[simp] theorem N_inv (g : G) : 𝒩.N g⁻¹ = 𝒩.N g := 𝒩.map_inv g
theorem N_eq_zero {g : G} : 𝒩.N g = 0 ↔ g = 1 :=
  ⟨𝒩.eq_one g, fun h => h ▸ 𝒩.map_one⟩
theorem N_pos {g : G} (hg : g ≠ 1) : 0 < 𝒩.N g :=
  (𝒩.nonneg g).lt_of_ne (fun h => hg (𝒩.eq_one g h.symm))
theorem N_mul_le (g h : G) : 𝒩.N (g * h) ≤ 𝒩.N g + 𝒩.N h := 𝒩.mul_le g h
theorem N_pow_le (g : G) (n : ℕ) : 𝒩.N (g ^ n) ≤ n * 𝒩.N g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc 𝒩.N (g ^ n * g) ≤ 𝒩.N (g ^ n) + 𝒩.N g := 𝒩.mul_le _ _
      _ ≤ n * 𝒩.N g + 𝒩.N g := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * 𝒩.N g := by push_cast; ring
theorem N_zpow_le (g : G) (n : ℤ) : 𝒩.N (g ^ n) ≤ |(n : ℝ)| * 𝒩.N g := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using 𝒩.N_pow_le g m
  · simpa using 𝒩.N_pow_le g m
theorem N_list_prod_le (l : List G) : 𝒩.N l.prod ≤ (l.map 𝒩.N).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    linarith [𝒩.mul_le a l.prod]
theorem abs_sub_le (g h : G) : |𝒩.N g - 𝒩.N h| ≤ 𝒩.N (g⁻¹ * h) := by
  have h1 := 𝒩.mul_le g (g⁻¹ * h)
  have h2 := 𝒩.mul_le h (h⁻¹ * g)
  rw [mul_inv_cancel_left] at h1 h2
  have h3 : 𝒩.N (h⁻¹ * g) = 𝒩.N (g⁻¹ * h) := by rw [← 𝒩.map_inv]; group
  rw [abs_le]; constructor <;> linarith
theorem escape' {g : G} {n : ℕ} (h : (n : ℝ) * 𝒩.N g ≤ 𝒩.C⁻¹) :
    (n : ℝ) * 𝒩.N g / 𝒩.C ≤ 𝒩.N (g ^ n) := by
  rw [div_le_iff₀ 𝒩.C_pos, mul_comm (𝒩.N _)]; exact 𝒩.escape g n h
def d (g h : G) : ℝ := 𝒩.N (g⁻¹ * h)
theorem d_def (g h : G) : 𝒩.d g h = 𝒩.N (g⁻¹ * h) := rfl
theorem d_nonneg (g h : G) : 0 ≤ 𝒩.d g h := 𝒩.nonneg _
@[simp] theorem d_self (g : G) : 𝒩.d g g = 0 := by simp [d]
theorem d_comm (g h : G) : 𝒩.d g h = 𝒩.d h g := by
  rw [d, d, ← 𝒩.map_inv]; group
theorem d_triangle (g h k : G) : 𝒩.d g k ≤ 𝒩.d g h + 𝒩.d h k := by
  have := 𝒩.mul_le (g⁻¹ * h) (h⁻¹ * k)
  rwa [show g⁻¹ * h * (h⁻¹ * k) = g⁻¹ * k by group] at this
@[simp] theorem d_mul_left (k g h : G) : 𝒩.d (k * g) (k * h) = 𝒩.d g h := by
  rw [d, d]; congr 1; group
@[simp] theorem d_one_left (g : G) : 𝒩.d 1 g = 𝒩.N g := by simp [d]
@[simp] theorem d_one_right (g : G) : 𝒩.d g 1 = 𝒩.N g := by simp [d]
@[simp] theorem d_self_mul (g h : G) : 𝒩.d g (g * h) = 𝒩.N h := by simp [d]
@[simp] theorem d_mul_self (g h : G) : 𝒩.d (g * h) g = 𝒩.N h := by
  rw [d_comm]; simp [d]
theorem d_eq_zero {g h : G} : 𝒩.d g h = 0 ↔ g = h := by
  rw [d, 𝒩.N_eq_zero, inv_mul_eq_one]
theorem d_le_sum (P : ℕ → G) (n : ℕ) :
    𝒩.d (P 0) (P n) ≤ ∑ i ∈ Finset.range n, 𝒩.d (P i) (P (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (𝒩.d_triangle _ (P n) _).trans (by linarith)
theorem isOpen_setOf_lt (r : ℝ) : IsOpen {g | 𝒩.N g < r} :=
  isOpen_lt 𝒩.continuous continuous_const
theorem isClosed_setOf_le (r : ℝ) : IsClosed {g | 𝒩.N g ≤ r} :=
  isClosed_le 𝒩.continuous continuous_const
theorem setOf_lt_mem_nhds {r : ℝ} (hr : 0 < r) : {g | 𝒩.N g < r} ∈ 𝓝 (1 : G) :=
  (𝒩.isOpen_setOf_lt r).mem_nhds (by simpa using hr)
theorem setOf_le_mem_nhds {r : ℝ} (hr : 0 < r) : {g | 𝒩.N g ≤ r} ∈ 𝓝 (1 : G) :=
  Filter.mem_of_superset (𝒩.setOf_lt_mem_nhds hr) fun x (hx : 𝒩.N x < r) => (hx.le : 𝒩.N x ≤ r)
theorem hasBasis_nhds_one :
    (𝓝 (1 : G)).HasBasis (fun r : ℝ => 0 < r) (fun r => {g | 𝒩.N g < r}) :=
  ⟨fun U => ⟨fun hU => 𝒩.small_subset U hU,
    fun ⟨_, hr, h⟩ => Filter.mem_of_superset (𝒩.setOf_lt_mem_nhds hr) h⟩⟩
theorem tendsto_nhds_one_iff {α : Type*} {l : Filter α} {f : α → G} :
    Tendsto f l (𝓝 1) ↔ Tendsto (fun x => 𝒩.N (f x)) l (𝓝 0) := by
  rw [𝒩.hasBasis_nhds_one.tendsto_right_iff, Metric.tendsto_nhds]
  refine forall₂_congr fun r _ => ?_
  simp [abs_of_nonneg (𝒩.nonneg _)]
theorem hasBasis_nhds [IsTopologicalGroup G] (g : G) :
    (𝓝 g).HasBasis (fun r : ℝ => 0 < r) (fun r => {h | 𝒩.d g h < r}) := by
  rw [← map_mul_left_nhds_one g]
  refine (𝒩.hasBasis_nhds_one.map _).to_hasBasis (fun r hr => ⟨r, hr, ?_⟩)
    (fun r hr => ⟨r, hr, ?_⟩)
  · intro h hh; exact ⟨g⁻¹ * h, by simpa [d] using hh, by simp⟩
  · rintro _ ⟨k, hk, rfl⟩; simpa [d] using hk
theorem tendsto_nhds_iff [IsTopologicalGroup G] {α : Type*} {l : Filter α} {f : α → G} {y : G} :
    Tendsto f l (𝓝 y) ↔ Tendsto (fun x => 𝒩.d y (f x)) l (𝓝 0) := by
  rw [(𝒩.hasBasis_nhds y).tendsto_right_iff, Metric.tendsto_nhds]
  refine forall₂_congr fun r _ => ?_
  simp [abs_of_nonneg (𝒩.d_nonneg _ _)]
theorem exists_isCompact_le [LocallyCompactSpace G] : ∃ r₀ > 0, IsCompact {g | 𝒩.N g ≤ r₀} := by
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨r, hr, hsub⟩ := 𝒩.small_subset K hK
  refine ⟨r / 2, half_pos hr, hKc.of_isClosed_subset (𝒩.isClosed_setOf_le _) ?_⟩
  intro g hg
  exact hsub (show 𝒩.N g < r by have hg' : 𝒩.N g ≤ r / 2 := hg; linarith)
theorem isCompact_setOf_le_of_le {r₀ r : ℝ} (h₀ : IsCompact {g | 𝒩.N g ≤ r₀}) (hr : r ≤ r₀) :
    IsCompact {g | 𝒩.N g ≤ r} :=
  h₀.of_isClosed_subset (𝒩.isClosed_setOf_le r) fun _ hg => le_trans hg hr
theorem N_le_of_pow_le {x : G} {n : ℕ} {δ : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹) (hn : 1 ≤ n)
    (hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒩.N (x ^ k) ≤ δ) : 𝒩.N x ≤ 𝒩.C * δ / n := by
  have hC := 𝒩.two_le_C
  have hCpos : 0 < 𝒩.C := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 𝒩.N x ≤ δ := by simpa using hx 1 le_rfl hn
  have ha0 := 𝒩.nonneg x
  have hδ0 : 0 ≤ δ := ha0.trans ha
  rcases ha0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  set a := 𝒩.N x with ha_def
  set C := 𝒩.C with hC_def
  have hCa0 : 0 < C * a := mul_pos hCpos hpos
  have h2C : 2 * C * δ ≤ C⁻¹ := by
    calc 2 * C * δ ≤ 2 * C * (2 * C ^ 2)⁻¹ := by gcongr
      _ = C⁻¹ := by field_simp
  have hCa : C * a ≤ 1 / 2 := by
    have : C * a ≤ C * δ := by gcongr
    have h1 : C * δ ≤ C⁻¹ / 2 := by linarith
    have h2 : C⁻¹ / 2 ≤ 1 / 4 := by linarith [𝒩.C_inv_le_half]
    linarith
  set q := ⌊(C * a)⁻¹⌋₊ with hq_def
  have hq1 : 1 ≤ q := by
    rw [Nat.one_le_floor_iff]
    rw [le_inv_comm₀ one_pos hCa0]; linarith
  have hqa : (q : ℝ) * a ≤ C⁻¹ := by
    have := Nat.floor_le (inv_nonneg.2 hCa0.le)
    calc (q : ℝ) * a ≤ (C * a)⁻¹ * a := by gcongr
      _ = C⁻¹ := by field_simp
  rcases le_or_gt n q with hnq | hqn
  · have h1 : (n : ℝ) * a ≤ C⁻¹ :=
      le_trans (by gcongr) hqa
    have h2 := 𝒩.escape x n h1
    have h3 := hx n hn le_rfl
    rw [le_div_iff₀ hn']
    nlinarith
  · exfalso
    have h2 := 𝒩.escape x q hqa
    have h3 := hx q hq1 hqn.le
    have h4 : (C * a)⁻¹ < q + 1 := Nat.lt_floor_add_one _
    have h5 : C⁻¹ < (q + 1) * a := by
      calc C⁻¹ = (C * a)⁻¹ * a := by field_simp
        _ < (q + 1) * a := by gcongr
    have h6 : (q : ℝ) * a ≤ C * δ := h2.trans (by gcongr)
    have h7 : δ ≤ C * δ := le_mul_of_one_le_left hδ0 (by linarith)
    nlinarith
theorem N_pow_le_of_pow_le {x : G} {n j : ℕ} {δ : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹) (hn : 1 ≤ n)
    (hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒩.N (x ^ k) ≤ δ) : 𝒩.N (x ^ j) ≤ j * (𝒩.C * δ / n) :=
  (𝒩.N_pow_le x j).trans (by gcongr; exact 𝒩.N_le_of_pow_le hδ hn hx)
theorem eq_one_of_forall_pow_le {x : G} {δ : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hx : ∀ k : ℕ, 𝒩.N (x ^ k) ≤ δ) : x = 1 := by
  by_contra hne
  have hpos := 𝒩.N_pos hne
  obtain ⟨n, hn⟩ := exists_nat_gt (𝒩.C * δ / 𝒩.N x)
  have hn1 : 1 ≤ n := by
    have : 0 ≤ 𝒩.C * δ / 𝒩.N x :=
      div_nonneg (mul_nonneg 𝒩.C_pos.le ((𝒩.nonneg x).trans (by simpa using hx 1))) hpos.le
    exact_mod_cast (show (1 : ℝ) ≤ n by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp only [Nat.cast_zero] at hn; linarith
      · exact_mod_cast h)
  have h := 𝒩.N_le_of_pow_le hδ hn1 (fun k _ _ => hx k)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hpos] at hn
  rw [le_div_iff₀ hn'] at h
  linarith
theorem noSmallSubgroups {G : Type*} [Group G] [TopologicalSpace G] (𝒩 : WeakGleasonNorm G) :
    NoSmallSubgroups G := by
  have hδ : (0 : ℝ) < (2 * 𝒩.C ^ 2)⁻¹ := by have := 𝒩.C_pos; positivity
  refine ⟨{g | 𝒩.N g < (2 * 𝒩.C ^ 2)⁻¹}, 𝒩.setOf_lt_mem_nhds hδ, fun S hS => ?_⟩
  rw [eq_bot_iff]
  intro x hx
  exact 𝒩.eq_one_of_forall_pow_le le_rfl fun k => (hS (S.pow_mem hx k)).le
def ofLE (C' : ℝ) (hC' : 𝒩.C ≤ C') : WeakGleasonNorm G where
  N := 𝒩.N
  C := C'
  two_le_C := 𝒩.two_le_C.trans hC'
  map_one := 𝒩.map_one
  map_inv := 𝒩.map_inv
  mul_le := 𝒩.mul_le
  eq_one := 𝒩.eq_one
  continuous := 𝒩.continuous
  small_subset := 𝒩.small_subset
  escape g n h := by
    have h' : (n : ℝ) * 𝒩.N g ≤ 𝒩.C⁻¹ := h.trans (inv_anti₀ 𝒩.C_pos hC')
    exact (𝒩.escape g n h').trans (by gcongr; exact 𝒩.nonneg _)
@[simp] theorem ofLE_N (C' : ℝ) (hC' : 𝒩.C ≤ C') : (𝒩.ofLE C' hC').N = 𝒩.N := rfl
@[simp] theorem ofLE_C (C' : ℝ) (hC' : 𝒩.C ≤ C') : (𝒩.ofLE C' hC').C = C' := rfl
def toGleasonNorm {K c : ℝ} (hc : 0 < c)
    (hcomm : ∀ g h, 𝒩.N g ≤ c → 𝒩.N h ≤ c → 𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h) :
    GleasonNorm G where
  toWeakGleasonNorm := 𝒩.ofLE (max 𝒩.C (max K c⁻¹)) (le_max_left _ _)
  commutator g h hg hh := by
    simp only [ofLE_N, ofLE_C] at hg hh ⊢
    have hCpos : 0 < max 𝒩.C (max K c⁻¹) := lt_of_lt_of_le 𝒩.C_pos (le_max_left _ _)
    have hcC : (max 𝒩.C (max K c⁻¹))⁻¹ ≤ c := by
      rw [inv_le_comm₀ hCpos hc]; exact (le_max_right _ _).trans' (le_max_right _ _)
    refine (hcomm g h (hg.trans hcC) (hh.trans hcC)).trans ?_
    have hK : K ≤ max 𝒩.C (max K c⁻¹) := (le_max_left _ _).trans (le_max_right _ _)
    have := mul_nonneg (𝒩.nonneg g) (𝒩.nonneg h)
    rw [mul_assoc, mul_assoc]; gcongr
@[simp] theorem toGleasonNorm_N {K c : ℝ} (hc : 0 < c)
    (hcomm : ∀ g h, 𝒩.N g ≤ c → 𝒩.N h ≤ c → 𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h) :
    (𝒩.toGleasonNorm hc hcomm).N = 𝒩.N := rfl
theorem continuous_of_mul_le [IsTopologicalGroup G] {N : G → ℝ} (map_inv : ∀ g, N g⁻¹ = N g)
    (mul_le : ∀ g h, N (g * h) ≤ N g + N h) (hN : ∀ r > 0, {g | N g < r} ∈ 𝓝 (1 : G)) :
    Continuous N := by
  refine continuous_iff_continuousAt.2 fun g => Metric.tendsto_nhds.2 fun ε hε => ?_
  have hlim : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    exact Continuous.tendsto' (by fun_prop) g 1 (inv_mul_cancel g)
  filter_upwards [hlim (hN ε hε)] with h hh
  have h1 := mul_le g (g⁻¹ * h)
  have h2 := mul_le h (h⁻¹ * g)
  rw [mul_inv_cancel_left] at h1 h2
  have h3 : N (h⁻¹ * g) = N (g⁻¹ * h) := by rw [← map_inv]; group
  have hh' : N (g⁻¹ * h) < ε := hh
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith
end WeakGleasonNorm
structure OneParam (G : Type*) [Group G] [TopologicalSpace G] where
  toFun : ℝ → G
  map_add' : ∀ s t, toFun (s + t) = toFun s * toFun t
  continuous' : Continuous toFun
namespace OneParam
variable {G : Type*} [Group G] [TopologicalSpace G]
instance : FunLike (OneParam G) ℝ G where
  coe := OneParam.toFun
  coe_injective X Y h := by cases X; cases Y; congr
@[simp] theorem toFun_eq_coe (X : OneParam G) : X.toFun = ⇑X := rfl
@[simp] theorem coe_mk (f : ℝ → G) (h₁ h₂) : ⇑(⟨f, h₁, h₂⟩ : OneParam G) = f := rfl
theorem ext {X Y : OneParam G} (h : ∀ t, X t = Y t) : X = Y := DFunLike.ext _ _ h
variable (X : OneParam G)
theorem map_add (s t : ℝ) : X (s + t) = X s * X t := X.map_add' s t
theorem continuous : Continuous X := X.continuous'
@[simp] theorem map_zero : X 0 = 1 := by
  have h := X.map_add 0 0
  rw [add_zero] at h
  exact (mul_eq_left.1 h.symm)
@[simp] theorem map_neg (t : ℝ) : X (-t) = (X t)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← X.map_add, neg_add_cancel, map_zero]
theorem map_sub (s t : ℝ) : X (s - t) = X s * (X t)⁻¹ := by
  rw [sub_eq_add_neg, map_add, map_neg]
theorem map_natCast_mul (n : ℕ) (t : ℝ) : X (n * t) = X t ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, map_add, ih, pow_succ]
theorem map_intCast_mul (n : ℤ) (t : ℝ) : X (n * t) = X t ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using X.map_natCast_mul m t
  · rw [Int.cast_neg, neg_mul, map_neg, Int.cast_natCast, map_natCast_mul, zpow_neg, zpow_natCast]
theorem commute (s t : ℝ) : Commute (X s) (X t) := by
  rw [Commute, SemiconjBy, ← map_add, ← map_add, add_comm]
theorem ext_of_eqOn {X Y : OneParam G} {T : ℝ} (hT : 0 < T) (h : Set.EqOn X Y (Set.Icc (-T) T)) :
    X = Y := by
  apply HSFormal.GY.OneParam.ext
  intro t
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hT.le) hk
  have hmem : t / k ∈ Set.Icc (-T) T := by
    rw [Set.mem_Icc, ← abs_le, abs_div, Nat.abs_cast, div_le_iff₀ hk0]
    rw [div_lt_iff₀ hT] at hk; linarith
  have ht : t = (k : ℝ) * (t / k) := by field_simp
  rw [ht, map_natCast_mul, map_natCast_mul, h hmem]
end OneParam
structure LocalExpStructure (G : Type*) [Group G] [TopologicalSpace G]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  exp : E → G
  continuous_exp : Continuous exp
  exp_add_smul : ∀ (X : E) (s t : ℝ), exp ((s + t) • X) = exp (s • X) * exp (t • X)
  chart : OpenPartialHomeomorph E G
  chart_coe : ⇑chart = exp
  zero_mem_source : (0 : E) ∈ chart.source
  c11 : ∃ δ > 0, ∃ K : ℝ, ∀ X Y : E, ‖X‖ < δ → ‖Y‖ < δ →
    exp X * exp Y ∈ chart.target ∧ ‖chart.symm (exp X * exp Y) - (X + Y)‖ ≤ K * ‖X‖ * ‖Y‖
  conj : ∀ g : G, ∃ A : E →L[ℝ] E, ∀ X : E, g * exp X * g⁻¹ = exp (A X)
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
@[simp] theorem exp_zero : S.exp 0 = 1 := by
  have h := S.exp_add_smul 0 0 0
  simp only [add_zero, smul_zero] at h
  exact mul_eq_left.1 h.symm
theorem exp_smul_add (X : E) (s t : ℝ) : S.exp ((s + t) • X) = S.exp (s • X) * S.exp (t • X) :=
  S.exp_add_smul X s t
@[simp] theorem exp_neg (X : E) : S.exp (-X) = (S.exp X)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h := S.exp_add_smul X (-1) 1
  simp only [neg_add_cancel, zero_smul, neg_smul, one_smul, exp_zero] at h
  exact h.symm
theorem exp_natCast_smul (n : ℕ) (X : E) : S.exp ((n : ℝ) • X) = S.exp X ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, S.exp_add_smul, ih, one_smul, pow_succ]
theorem exp_nsmul (n : ℕ) (X : E) : S.exp (n • X) = S.exp X ^ n := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, exp_natCast_smul]
theorem exp_intCast_smul (n : ℤ) (X : E) : S.exp ((n : ℝ) • X) = S.exp X ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using S.exp_natCast_smul m X
  · rw [Int.cast_neg, neg_smul, exp_neg, Int.cast_natCast, exp_natCast_smul, zpow_neg,
      zpow_natCast]
theorem commute_exp_smul (X : E) (s t : ℝ) : Commute (S.exp (s • X)) (S.exp (t • X)) := by
  rw [Commute, SemiconjBy, ← S.exp_add_smul, ← S.exp_add_smul, add_comm]
def toOneParam (X : E) : OneParam G where
  toFun t := S.exp (t • X)
  map_add' s t := S.exp_add_smul X s t
  continuous' := S.continuous_exp.comp (continuous_id.smul continuous_const)
@[simp] theorem toOneParam_apply (X : E) (t : ℝ) : S.toOneParam X t = S.exp (t • X) := rfl
theorem exp_mem_target {X : E} (hX : X ∈ S.chart.source) : S.exp X ∈ S.chart.target := by
  rw [← S.chart_coe]; exact S.chart.map_source hX
theorem symm_exp {X : E} (hX : X ∈ S.chart.source) : S.chart.symm (S.exp X) = X := by
  rw [← S.chart_coe]; exact S.chart.left_inv hX
theorem exp_symm {y : G} (hy : y ∈ S.chart.target) : S.exp (S.chart.symm y) = y := by
  rw [← S.chart_coe]; exact S.chart.right_inv hy
theorem symm_mem_source {y : G} (hy : y ∈ S.chart.target) : S.chart.symm y ∈ S.chart.source :=
  S.chart.map_target hy
theorem one_mem_target : (1 : G) ∈ S.chart.target := by
  simpa using S.exp_mem_target S.zero_mem_source
@[simp] theorem symm_one : S.chart.symm 1 = 0 := by
  simpa using S.symm_exp S.zero_mem_source
theorem injOn_exp : Set.InjOn S.exp S.chart.source := by
  rw [← S.chart_coe]; exact S.chart.injOn
theorem source_mem_nhds : S.chart.source ∈ 𝓝 (0 : E) :=
  S.chart.open_source.mem_nhds S.zero_mem_source
theorem target_mem_nhds : S.chart.target ∈ 𝓝 (1 : G) :=
  S.chart.open_target.mem_nhds S.one_mem_target
theorem clm_ext {A B : E →L[ℝ] E} (h : ∀ X, S.exp (A X) = S.exp (B X)) : A = B := by
  have hA : Tendsto A (𝓝 0) (𝓝 0) := by simpa using A.continuous.tendsto 0
  have hB : Tendsto B (𝓝 0) (𝓝 0) := by simpa using B.continuous.tendsto 0
  have hU : {X : E | A X ∈ S.chart.source ∧ B X ∈ S.chart.source} ∈ 𝓝 (0 : E) :=
    Filter.inter_mem (hA S.source_mem_nhds) (hB S.source_mem_nhds)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  ext X
  set c : ℝ := ε / (2 * (‖X‖ + 1)) with hc_def
  have hc : 0 < c := by positivity
  have hcX : c • X ∈ Metric.ball (0 : E) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hc.le]
    calc c * ‖X‖ < c * (‖X‖ + 1) := by gcongr; linarith
      _ = ε / 2 := by rw [hc_def]; field_simp
      _ < ε := half_lt_self hε
  obtain ⟨h1, h2⟩ := hball hcX
  have := S.injOn_exp h1 h2 (h _)
  rw [map_smul, map_smul] at this
  exact smul_right_injective E hc.ne' this
theorem symm_exp_of_forall_mem_target {W : E}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, S.exp (s • W) ∈ S.chart.target) :
    S.chart.symm (S.exp W) = W := by
  set T : Set ℝ := {s | S.chart.symm (S.exp (s • W)) = s • W} with hT
  have hray : Continuous fun s : ℝ => s • W := continuous_id.smul continuous_const
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ T := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · have hc : ContinuousOn (fun s : ℝ => (S.chart.symm (S.exp (s • W)), s • W))
          (Set.Icc 0 1) :=
        (S.chart.continuousOn_symm.comp (S.continuous_exp.comp hray).continuousOn
          fun s hs => h s hs).prodMk hray.continuousOn
      have := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
      convert this using 1
      ext s
      simp only [hT, Set.mem_inter_iff, Set.mem_preimage, Set.mem_diagonal_iff, Set.mem_ofPred_eq]
      exact and_comm
    · simp [hT]
    · rintro x ⟨hxT, hx⟩
      have hxs : x • W ∈ S.chart.source := by
        have hx' : S.chart.symm (S.exp (x • W)) = x • W := hxT
        rw [← hx']; exact S.symm_mem_source (h x (Set.Ico_subset_Icc_self hx))
      have hev : ∀ᶠ s in 𝓝 x, s • W ∈ S.chart.source :=
        hray.continuousAt.preimage_mem_nhds (S.chart.open_source.mem_nhds hxs)
      exact nhdsWithin_le_nhds (hev.mono fun s hs => S.symm_exp hs)
  have h1 : S.chart.symm (S.exp ((1 : ℝ) • W)) = (1 : ℝ) • W := hsub ⟨zero_le_one, le_rfl⟩
  simpa using h1
theorem mem_source_of_forall_mem_target {W : E}
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, S.exp (s • W) ∈ S.chart.target) : W ∈ S.chart.source := by
  rw [← S.symm_exp_of_forall_mem_target h]
  exact S.symm_mem_source (by simpa using h 1 ⟨zero_le_one, le_rfl⟩)
def mu (X Y : E) : E := S.chart.symm (S.exp X * S.exp Y)
theorem mu_def (X Y : E) : S.mu X Y = S.chart.symm (S.exp X * S.exp Y) := rfl
theorem exp_mu {X Y : E} (h : S.exp X * S.exp Y ∈ S.chart.target) :
    S.exp (S.mu X Y) = S.exp X * S.exp Y :=
  S.exp_symm h
def ContDiffMu : Prop :=
  ∃ ρ > 0, ContDiffOn ℝ ∞ (fun p : E × E => S.mu p.1 p.2) (Metric.ball 0 ρ ×ˢ Metric.ball 0 ρ) ∧
    ∀ X Y : E, ‖X‖ < ρ → ‖Y‖ < ρ → S.exp X * S.exp Y ∈ S.chart.target
theorem trotter (X Y : E) :
    Tendsto (fun n : ℕ => (S.exp ((n : ℝ)⁻¹ • X) * S.exp ((n : ℝ)⁻¹ • Y)) ^ n) atTop
      (𝓝 (S.exp (X + Y))) := by
  obtain ⟨δ, hδ, K, hK⟩ := S.c11
  have h0 : ∀ Z : E, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • Z) atTop (𝓝 0) := fun Z => by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const Z
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ)⁻¹ • X‖ < δ ∧ ‖(n : ℝ)⁻¹ • Y‖ < δ :=
    ((h0 X).norm.eventually (gt_mem_nhds (by simpa using hδ))).and
      ((h0 Y).norm.eventually (gt_mem_nhds (by simpa using hδ)))
  set Z : ℕ → E := fun n => S.mu ((n : ℝ)⁻¹ • X) ((n : ℝ)⁻¹ • Y) with hZ
  have heq : ∀ᶠ n : ℕ in atTop,
      S.exp ((n : ℝ) • Z n) = (S.exp ((n : ℝ)⁻¹ • X) * S.exp ((n : ℝ)⁻¹ • Y)) ^ n := by
    filter_upwards [hsmall] with n hn
    rw [exp_natCast_smul, hZ, S.exp_mu (hK _ _ hn.1 hn.2).1]
  have hbound : ∀ᶠ n : ℕ in atTop, ‖(n : ℝ) • Z n - (X + Y)‖ ≤ K * ‖X‖ * ‖Y‖ * (n : ℝ)⁻¹ := by
    filter_upwards [hsmall, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 := (hK _ _ hn.1 hn.2).2
    have h2 : (n : ℝ) • Z n - (X + Y) =
        (n : ℝ) • (Z n - ((n : ℝ)⁻¹ • X + (n : ℝ)⁻¹ • Y)) := by
      rw [smul_sub, smul_add, smul_inv_smul₀ hn0.ne', smul_inv_smul₀ hn0.ne']
    rw [h2, norm_smul, Real.norm_of_nonneg hn0.le]
    calc (n : ℝ) * ‖Z n - ((n : ℝ)⁻¹ • X + (n : ℝ)⁻¹ • Y)‖
        ≤ n * (K * ‖(n : ℝ)⁻¹ • X‖ * ‖(n : ℝ)⁻¹ • Y‖) := by gcongr; exact h1
      _ = K * ‖X‖ * ‖Y‖ * (n : ℝ)⁻¹ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn0.le)]
        field_simp
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) • Z n) atTop (𝓝 (X + Y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hbound ?_
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K * ‖X‖ * ‖Y‖)
  exact ((S.continuous_exp.tendsto _).comp hlim).congr' heq
def chartOfInjOn (exp : E → G) (hexp : Continuous exp) {U : Set E} (hU : IsOpen U)
    (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    OpenPartialHomeomorph E G :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv exp U) hexp.continuousOn
    (by
      show IsOpenMap (U.domRestrict exp)
      intro W hW
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hW
      have : U.domRestrict exp '' (Subtype.val ⁻¹' V) = exp '' (V ∩ U) := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.domRestrict,
          Set.mem_inter_iff]
        constructor
        · rintro ⟨x, hxU, hxV, rfl⟩; exact ⟨x, ⟨hxV, hxU⟩, rfl⟩
        · rintro ⟨x, ⟨hxV, hxU⟩, rfl⟩; exact ⟨x, hxU, hxV, rfl⟩
      rw [this]
      exact hopen _ Set.inter_subset_right (hV.inter hU))
    hU
omit [Group G] [NormedSpace ℝ E] in
@[simp] theorem coe_chartOfInjOn (exp : E → G) (hexp : Continuous exp) {U : Set E} (hU : IsOpen U)
    (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    ⇑(chartOfInjOn exp hexp hU hinj hopen) = exp := rfl
omit [Group G] [NormedSpace ℝ E] in
@[simp] theorem chartOfInjOn_source (exp : E → G) (hexp : Continuous exp) {U : Set E}
    (hU : IsOpen U) (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    (chartOfInjOn exp hexp hU hinj hopen).source = U := rfl
omit [Group G] [NormedSpace ℝ E] in
@[simp] theorem chartOfInjOn_target (exp : E → G) (hexp : Continuous exp) {U : Set E}
    (hU : IsOpen U) (hinj : Set.InjOn exp U) (hopen : ∀ V ⊆ U, IsOpen V → IsOpen (exp '' V)) :
    (chartOfInjOn exp hexp hU hinj hopen).target = exp '' U := rfl
def transport {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (e : E ≃L[ℝ] E') :
    LocalExpStructure G E' where
  exp X := S.exp (e.symm X)
  continuous_exp := S.continuous_exp.comp e.symm.continuous
  exp_add_smul X s t := by simp only [map_smul]; exact S.exp_add_smul _ s t
  chart := e.symm.toHomeomorph.transOpenPartialHomeomorph S.chart
  chart_coe := by ext X; simp [S.chart_coe]
  zero_mem_source := by simpa using S.zero_mem_source
  c11 := by
    obtain ⟨δ, hδ, K, hK⟩ := S.c11
    set a := ‖(e.symm : E' →L[ℝ] E)‖ + 1 with ha
    have ha0 : 0 < a := by positivity
    have hsmall : ∀ X : E', ‖X‖ < δ / a → ‖e.symm X‖ ≤ a * ‖X‖ ∧ ‖e.symm X‖ < δ := fun X hX => by
      have h1 : ‖e.symm X‖ ≤ a * ‖X‖ :=
        ((e.symm : E' →L[ℝ] E).le_opNorm X).trans (by gcongr; linarith)
      refine ⟨h1, h1.trans_lt ?_⟩
      rwa [lt_div_iff₀ ha0, mul_comm] at hX
    refine ⟨δ / a, by positivity, ‖(e : E →L[ℝ] E')‖ * |K| * a ^ 2, fun X Y hX hY => ?_⟩
    obtain ⟨hX1, hX2⟩ := hsmall X hX
    obtain ⟨hY1, hY2⟩ := hsmall Y hY
    obtain ⟨h1, h2⟩ := hK _ _ hX2 hY2
    refine ⟨by simpa using h1, ?_⟩
    have heq : e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y))) - (X + Y) =
        e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y)) - (e.symm X + e.symm Y)) := by
      simp
    change ‖e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y))) - (X + Y)‖ ≤ _
    rw [heq]
    calc ‖e (S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y)) - (e.symm X + e.symm Y))‖
        ≤ ‖(e : E →L[ℝ] E')‖ *
            ‖S.chart.symm (S.exp (e.symm X) * S.exp (e.symm Y)) - (e.symm X + e.symm Y)‖ :=
          (e : E →L[ℝ] E').le_opNorm _
      _ ≤ ‖(e : E →L[ℝ] E')‖ * (|K| * (a * ‖X‖) * (a * ‖Y‖)) := by
          gcongr
          refine h2.trans ?_
          gcongr
          · exact le_abs_self K
      _ = ‖(e : E →L[ℝ] E')‖ * |K| * a ^ 2 * ‖X‖ * ‖Y‖ := by ring
  conj g := by
    obtain ⟨A, hA⟩ := S.conj g
    exact ⟨(e : E →L[ℝ] E').comp (A.comp (e.symm : E' →L[ℝ] E)), fun X => by simp [hA]⟩
@[simp] theorem transport_exp {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E ≃L[ℝ] E') (X : E') : (S.transport e).exp X = S.exp (e.symm X) := rfl
end LocalExpStructure
end HSFormal.GY
end
end
section
open Set Filter Topology
open scoped ContDiff
namespace AlmostConnected.Recognition
end AlmostConnected.Recognition
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology Manifold
open scoped ContDiff Manifold
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
def AdAux (g : G) : E →L[ℝ] E := Classical.choose (S.conj g)
theorem AdAux_spec (g : G) (X : E) : g * S.exp X * g⁻¹ = S.exp (S.AdAux g X) :=
  Classical.choose_spec (S.conj g) X
theorem AdAux_eq {g : G} {A : E →L[ℝ] E} (hA : ∀ X, g * S.exp X * g⁻¹ = S.exp (A X)) :
    S.AdAux g = A :=
  S.clm_ext fun X => by rw [← AdAux_spec, hA]
theorem AdAux_one : S.AdAux 1 = 1 :=
  S.AdAux_eq fun X => by simp
theorem AdAux_mul (g h : G) : S.AdAux (g * h) = S.AdAux g * S.AdAux h :=
  S.AdAux_eq fun X => by
    rw [mul_apply_eq_comp, ← AdAux_spec, ← AdAux_spec]
    group
def AdHom : G →* (E →L[ℝ] E) where
  toFun := S.AdAux
  map_one' := S.AdAux_one
  map_mul' := S.AdAux_mul
def Ad : G →* (E →L[ℝ] E)ˣ := S.AdHom.toHomUnits
@[simp] theorem coe_Ad (g : G) : (S.Ad g : E →L[ℝ] E) = S.AdAux g := rfl
theorem coe_Ad_inv (g : G) : ((S.Ad g)⁻¹ : (E →L[ℝ] E)ˣ) = S.Ad g⁻¹ := (map_inv S.Ad g).symm
theorem Ad_spec (g : G) (X : E) : g * S.exp X * g⁻¹ = S.exp ((S.Ad g : E →L[ℝ] E) X) :=
  S.AdAux_spec g X
theorem Ad_eq {g : G} {A : E →L[ℝ] E} (hA : ∀ X, g * S.exp X * g⁻¹ = S.exp (A X)) :
    (S.Ad g : E →L[ℝ] E) = A :=
  S.AdAux_eq hA
theorem Ad_mul_apply (g h : G) (X : E) :
    (S.Ad (g * h) : E →L[ℝ] E) X = (S.Ad g : E →L[ℝ] E) ((S.Ad h : E →L[ℝ] E) X) := by
  rw [map_mul, Units.val_mul, mul_apply_eq_comp]
section Continuity
variable [IsTopologicalGroup G]
theorem tendsto_Ad_apply_of_forall_mem_source {Y : E}
    (hY : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • Y ∈ S.chart.source) :
    Tendsto (fun g => (S.Ad g : E →L[ℝ] E) Y) (𝓝 1) (𝓝 Y) := by
  have hcont : Continuous fun p : G × ℝ => p.1 * S.exp (p.2 • Y) * p.1⁻¹ := by
    have : Continuous fun p : G × ℝ => S.exp (p.2 • Y) :=
      S.continuous_exp.comp (continuous_snd.smul continuous_const)
    exact (continuous_fst.mul this).mul continuous_fst.inv
  have hev : ∀ᶠ g in 𝓝 (1 : G), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      g * S.exp (s • Y) * g⁻¹ ∈ S.chart.target := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hmem : (1 : G) * S.exp (s • Y) * (1 : G)⁻¹ ∈ S.chart.target := by
      simpa using S.exp_mem_target (hY s hs)
    exact hcont.continuousAt.preimage_mem_nhds (S.chart.open_target.mem_nhds hmem)
  have heq : ∀ᶠ g in 𝓝 (1 : G),
      S.chart.symm (g * S.exp Y * g⁻¹) = (S.Ad g : E →L[ℝ] E) Y := by
    filter_upwards [hev] with g hg
    rw [Ad_spec]
    refine S.symm_exp_of_forall_mem_target fun s hs => ?_
    rw [← map_smul, ← Ad_spec]
    exact hg s hs
  have hY1 : S.exp Y ∈ S.chart.target :=
    S.exp_mem_target (by simpa using hY 1 ⟨zero_le_one, le_rfl⟩)
  have hlim : Tendsto (fun g : G => g * S.exp Y * g⁻¹) (𝓝 1) (𝓝 (S.exp Y)) := by
    have : Continuous fun g : G => g * S.exp Y * g⁻¹ := by fun_prop
    simpa using this.tendsto (1 : G)
  have h2 := (S.chart.continuousAt_symm hY1).tendsto.comp hlim
  rw [S.symm_exp (by simpa using hY 1 ⟨zero_le_one, le_rfl⟩)] at h2
  exact h2.congr' heq
theorem tendsto_Ad_apply_one (X : E) :
    Tendsto (fun g => (S.Ad g : E →L[ℝ] E) X) (𝓝 1) (𝓝 X) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 S.source_mem_nhds
  set c : ℝ := r / (2 * (‖X‖ + 1)) with hc_def
  have hc : 0 < c := by positivity
  have hcX : ‖c • X‖ < r := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    calc c * ‖X‖ < c * (‖X‖ + 1) := by gcongr; linarith
      _ = r / 2 := by rw [hc_def]; field_simp
      _ < r := half_lt_self hr
  have hY : ∀ s ∈ Set.Icc (0 : ℝ) 1, s • (c • X) ∈ S.chart.source := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
    calc s * ‖c • X‖ ≤ 1 * ‖c • X‖ := by gcongr; exact hs.2
      _ < r := by rwa [one_mul]
  have h := (S.tendsto_Ad_apply_of_forall_mem_source hY).const_smul c⁻¹
  simp only [map_smul, smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h
  exact h
theorem continuous_Ad_apply (X : E) : Continuous fun g => (S.Ad g : E →L[ℝ] E) X := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  have h1 : Tendsto (fun g : G => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
    have : Continuous fun g : G => g₀⁻¹ * g := by fun_prop
    simpa using this.tendsto g₀
  have h2 := ((S.Ad g₀ : E →L[ℝ] E).continuous.tendsto X).comp
    ((S.tendsto_Ad_apply_one X).comp h1)
  refine h2.congr fun g => ?_
  simp only [Function.comp_apply]
  rw [← Ad_mul_apply, mul_inv_cancel_left]
variable [FiniteDimensional ℝ E]
theorem continuous_Ad : Continuous fun g => (S.Ad g : E →L[ℝ] E) :=
  continuous_clm_apply.2 S.continuous_Ad_apply
theorem continuous_Ad_units : Continuous S.Ad := by
  refine Units.continuous_iff.2 ⟨S.continuous_Ad, ?_⟩
  have : (fun g => ((S.Ad g)⁻¹ : (E →L[ℝ] E)ˣ).val) = fun g => (S.Ad g⁻¹ : E →L[ℝ] E) := by
    funext g; rw [coe_Ad_inv]
  rw [this]
  exact S.continuous_Ad.comp continuous_inv
end Continuity
section Hadamard
variable [IsTopologicalGroup G] [FiniteDimensional ℝ E]
local instance completeSpaceOfFD : CompleteSpace E := FiniteDimensional.complete ℝ E
def AdLine (X : E) : ContinuousMonoidHom (Multiplicative ℝ) (E →L[ℝ] E)ˣ where
  toFun t := S.Ad (S.exp (Multiplicative.toAdd t • X))
  map_one' := by simp
  map_mul' s t := by simp only [toAdd_mul, S.exp_add_smul, map_mul]
  continuous_toFun :=
    S.continuous_Ad_units.comp (S.continuous_exp.comp (continuous_toAdd.smul continuous_const))
end Hadamard
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace AlmostConnected.Recognition
open Set Filter Topology NormedSpace MeasureTheory
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
theorem exists_generator (f : ℝ → A) (hf : Continuous f) (f0 : f 0 = 1)
    (hm : ∀ s t, f (s+t) = f s * f t) :
    ∃ a : A, ∀ t : ℝ, f t = exp (t • a) := by
  let g (t : ℝ) := ∫ u in 0..t, f u
  have hg (t : ℝ) : HasDerivAt g (f t) t := (hf.integral_hasStrictDerivAt 0 t).hasDerivAt
  have tau : Tendsto (fun r : ℝ => r⁻¹ • g r) (𝓝[≠] 0) (𝓝 1) := by
    simpa [g,f0] using (hg 0).tendsto_slope_zero
  obtain ⟨r,hr⟩ := (tau.eventually (Units.isOpen.mem_nhds (isUnit_one : IsUnit (1:A)))).exists
  let w := hr.unit
  have hw : (w:A) = r⁻¹ • g r := hr.unit_spec
  have identity (t : ℝ) : f t * (w:A) = r⁻¹ • (g (t+r) - g t) := by
    rw [hw, mul_smul_comm]
    congr 1
    have h := (ContinuousLinearMap.mul ℝ A (f t)).intervalIntegral_comp_comm (μ := volume) (hf.intervalIntegrable 0 r)
    change (∫ x in 0..r, f t * f x) = f t * g r at h
    rw [← h]
    simp_rw [← hm]
    change _ = (∫ x in 0..(t+r), f x) - ∫ x in 0..t, f x
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
    simpa [add_comm t] using intervalIntegral.integral_comp_add_right (a := 0) (b := r) f t
  have ident (t : ℝ) : f t = (r⁻¹ • (g (t+r) - g t)) * (↑w⁻¹ : A) := by
    rw [← identity, mul_assoc, Units.mul_inv, mul_one]
  have dif : Differentiable ℝ f := by
    intro t
    have h := (((hg (t+r)).scomp (h := fun s : ℝ => s+r) t ((hasDerivAt_id' t).add_const r)).sub (hg t))
    have h' := (h.const_smul r⁻¹).mul_const (↑w⁻¹ : A)
    exact h'.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall (fun s => ident s))
  let a := deriv f 0
  have d0 : HasDerivAt f a 0 := (dif 0).hasDerivAt
  have da (t : ℝ) : HasDerivAt f (f t * a) t := by
    have d : HasDerivAt f a (t-t) := by simpa using d0
    have h := ((d.scomp (h := fun s : ℝ => s-t) t ((hasDerivAt_id' t).sub_const t)).const_mul (f t))
    apply (show HasDerivAt (fun s => f t * f (s-t)) (f t * a) t from by simpa using! h).congr_of_eventuallyEq
    exact Eventually.of_forall fun s => by change f s = f t * f (s-t); rw [← hm]; congr 1; abel
  let k (t : ℝ) := f t * exp (t • (-a))
  have dk (t : ℝ) : HasDerivAt k 0 t := by
    have d := (da t).mul (hasDerivAt_exp_smul_const' (-a) t)
    simpa [k,mul_assoc, Pi.mul_def] using! d
  have one (t : ℝ) : k t = 1 := by
    simpa [k,f0] using is_const_of_deriv_eq_zero (fun s => (dk s).differentiableAt)
      (fun s => (dk s).deriv) t 0
  let : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  refine ⟨a, fun t => ?_⟩
  have h := congrArg (fun z : A => z * exp (t • a)) (one t)
  change f t * exp (t • -a) * exp (t • a) = 1 * exp (t • a) at h
  simpa only [smul_neg, mul_assoc, ← exp_add_of_commute (Commute.refl (t • a)).neg_left,
    neg_add_cancel, exp_zero, mul_one, one_mul] using h
theorem generator_unique {a b : A} (h : ∀ t : ℝ, exp (t • a) = exp (t • b)) : a = b := by
  have d := (hasDerivAt_exp_smul_const a (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => (h t).symm)
  simpa using d.unique (hasDerivAt_exp_smul_const b (0:ℝ))
end AlmostConnected.Recognition
end
end
section
open Filter Topology NormedSpace
namespace AlmostConnected.Recognition
theorem banach_trotter {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℚ A]
    [CompleteSpace A] (a b : A) (t : ℝ) :
    Tendsto (fun n : ℕ => (exp ((t / n) • a) * exp ((t / n) • b))^n)
      atTop (𝓝 (exp (t • (a+b)))) := by
  let e := ContinuousLinearEquiv.refl ℝ A
  have he : HasStrictFDerivAt exp (e : A →L[ℝ] A) (0:A) := hasStrictFDerivAt_exp_zero
  let L := he.localInverse exp e 0
  have l1 : L (1:A) = 0 := by simpa [L] using he.localInverse_apply_image
  have ld : HasFDerivAt L (ContinuousLinearMap.id ℝ A) (1:A) := by
    simpa [L,e] using he.to_localInverse.hasFDerivAt
  have right : ∀ᶠ z : A in 𝓝 1, exp (L z) = z := by simpa [L] using he.eventually_right_inverse
  let g (s : ℝ) := exp (s • (t • a)) * exp (s • (t • b))
  have g0 : g 0 = 1 := by simp [g]
  have dg : HasDerivAt g (t • (a+b)) 0 := by
    simpa [g,smul_add,add_comm,Pi.mul_def] using ((hasDerivAt_exp_smul_const (t • a) (0:ℝ)).mul
      (hasDerivAt_exp_smul_const (t • b) (0:ℝ)))
  have dlog : HasDerivAt (fun s => L (g s)) (t • (a+b)) 0 := by
    have d : HasFDerivAt L (ContinuousLinearMap.id ℝ A) (g 0) := g0.symm ▸ ld
    simpa [Function.comp_def] using d.comp_hasDerivAt 0 dg
  have tau : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_nhds_zero_nat,?_⟩
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp [hn.ne']
  have scale : Tendsto (fun n : ℕ => (n:ℝ) • L (g (n:ℝ)⁻¹)) atTop (𝓝 (t • (a+b))) := by
    simpa [Function.comp_def,g0,l1] using dlog.tendsto_slope_zero.comp tau
  have eqs := (dg.continuousAt.tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin tau)).eventually
    (g0.symm ▸ right)
  apply (exp_continuous.continuousAt.tendsto.comp scale).congr'
  filter_upwards [eqs] with n hn
  change exp ((n:ℝ) • L (g (n:ℝ)⁻¹)) = _
  rw [Nat.cast_smul_eq_nsmul ℝ, exp_nsmul]
  rw [show exp (L (g (n:ℝ)⁻¹)) = g (n:ℝ)⁻¹ from hn]
  simp [g,smul_smul,div_eq_mul_inv,mul_comm]
end AlmostConnected.Recognition
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (S : LocalExpStructure G E)
section Hadamard
local instance completeSpaceAdjoint : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
theorem exists_Ad_exp_smul (X : E) :
    ∃ a : E →L[ℝ] E, ∀ t : ℝ, (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • a) := by
  let f (t : ℝ) : E →L[ℝ] E := S.Ad (S.exp (t • X))
  apply AlmostConnected.Recognition.exists_generator f
  · exact S.continuous_Ad.comp (S.continuous_exp.comp (continuous_id.smul continuous_const))
  · simpa [f] using S.AdAux_one
  · intro s t; simpa [f,S.exp_add_smul] using S.AdAux_mul (S.exp (s • X)) (S.exp (t • X))
def adFun (X : E) : E →L[ℝ] E := Classical.choose (S.exists_Ad_exp_smul X)
theorem Ad_exp_smul_adFun (X : E) (t : ℝ) :
    (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • S.adFun X) :=
  Classical.choose_spec (S.exists_Ad_exp_smul X) t
theorem adFun_eq {X : E} {a : E →L[ℝ] E}
    (ha : ∀ t : ℝ, (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • a)) :
    S.adFun X = a :=
  AlmostConnected.Recognition.generator_unique fun t => by rw [← Ad_exp_smul_adFun, ha]
theorem adFun_smul (c : ℝ) (X : E) : S.adFun (c • X) = c • S.adFun X :=
  S.adFun_eq fun t => by rw [smul_smul, Ad_exp_smul_adFun, smul_smul]
theorem adFun_add (X Y : E) : S.adFun (X + Y) = S.adFun X + S.adFun Y := by
  refine S.adFun_eq fun t => ?_
  have h1 := (S.continuous_Ad.tendsto _).comp (S.trotter (t • X) (t • Y))
  have h2 := AlmostConnected.Recognition.banach_trotter (S.adFun X) (S.adFun Y) t
  have heq : (fun n : ℕ => (NormedSpace.exp ((t / n) • S.adFun X) *
      NormedSpace.exp ((t / n) • S.adFun Y)) ^ n) =
      (fun g : G => (S.Ad g : E →L[ℝ] E)) ∘ fun n : ℕ =>
        (S.exp ((n : ℝ)⁻¹ • t • X) * S.exp ((n : ℝ)⁻¹ • t • Y)) ^ n := by
    funext n
    simp only [Function.comp_apply, map_pow, map_mul, Units.val_pow_eq_pow_val, Units.val_mul,
      smul_smul, Ad_exp_smul_adFun]
    rw [div_eq_inv_mul]
  rw [heq] at h2
  simpa only [smul_add] using tendsto_nhds_unique h1 h2
def ad : E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := S.adFun
      map_add' := S.adFun_add
      map_smul' := S.adFun_smul }
theorem ad_apply (X : E) : S.ad X = S.adFun X := rfl
theorem Ad_exp_smul (X : E) (t : ℝ) :
    (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • S.ad X) :=
  S.Ad_exp_smul_adFun X t
theorem Ad_exp (X : E) : (S.Ad (S.exp X) : E →L[ℝ] E) = NormedSpace.exp (S.ad X) := by
  simpa using S.Ad_exp_smul X 1
theorem ad_eq {X : E} {a : E →L[ℝ] E}
    (ha : ∀ t : ℝ, (S.Ad (S.exp (t • X)) : E →L[ℝ] E) = NormedSpace.exp (t • a)) : S.ad X = a :=
  S.adFun_eq ha
theorem exp_mul_exp_mul_exp_neg (X Y : E) :
    S.exp X * S.exp Y * S.exp (-X) = S.exp (NormedSpace.exp (S.ad X) Y) := by
  rw [exp_neg, Ad_spec, Ad_exp]
end Hadamard
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology MeasureTheory
open scoped ContDiff
theorem tendsto_riemannSum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {F : ℝ → V} (hF : Continuous F) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, F (j / n)) atTop
      (𝓝 (∫ t in Set.Icc (0 : ℝ) 1, F t)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt η⁻¹
  refine ⟨N, fun n hn => ?_⟩
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le ((inv_pos.2 hη).trans hN) hNn
  have h1n : (n : ℝ)⁻¹ < η := by
    rw [inv_lt_comm₀ hn0 hη]; exact lt_of_lt_of_le hN hNn
  set a : ℕ → ℝ := fun j => j / n with ha_def
  have hint : ∀ k < n, IntervalIntegrable F volume (a k) (a (k + 1)) :=
    fun k _ => hF.intervalIntegrable _ _
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = 0 := by simp [a]
  have han : a n = 1 := by simp [a, div_self hn0.ne']
  rw [ha0, han] at hsum
  rw [← hsum, dist_eq_norm, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have hlen : ∀ j : ℕ, a (j + 1) - a j = (n : ℝ)⁻¹ := fun j => by
    simp only [a]; push_cast; field_simp; ring
  calc ‖∑ j ∈ Finset.range n, ((n : ℝ)⁻¹ • F (j / n) - ∫ x in a j..a (j + 1), F x)‖
      ≤ ∑ j ∈ Finset.range n, ‖(n : ℝ)⁻¹ • F (j / n) - ∫ x in a j..a (j + 1), F x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range n, ε / 2 * (n : ℝ)⁻¹ := by
        gcongr with j hj
        have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
        have hconst : (n : ℝ)⁻¹ • F (j / n) = ∫ _ in a j..a (j + 1), F (j / n) := by
          rw [intervalIntegral.integral_const, hlen]
        rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
          (hF.intervalIntegrable _ _)]
        have hle : a j ≤ a (j + 1) := by linarith [hlen j, inv_pos.2 hn0]
        calc _ ≤ ε / 2 * |a (j + 1) - a j| := by
              refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
              rw [Set.uIoc_of_le hle] at hx
              obtain ⟨hx1, hx2⟩ := hx
              have hx1' : (j : ℝ) / n < x := hx1
              have hx2' : x ≤ ((j + 1 : ℕ) : ℝ) / n := hx2
              have hj0 : (0 : ℝ) ≤ j / n := by positivity
              have hjx : x - j / n ≤ (n : ℝ)⁻¹ := by
                have := hlen j; simp only [a] at this; linarith
              have hx1n : x ≤ 1 := by
                refine hx2'.trans ?_
                rw [div_le_one hn0]; push_cast; exact hj'
              rw [← dist_eq_norm]
              refine (hunif (j / n) ⟨hj0, ?_⟩ x ⟨by linarith, hx1n⟩ ?_).le
              · linarith
              · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          _ = ε / 2 * (n : ℝ)⁻¹ := by rw [hlen, abs_of_pos (inv_pos.2 hn0)]
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ < ε := half_lt_self hε
theorem inv_pow_mul_mul_pow {M : Type*} [Group M] (a b : M) (n : ℕ) :
    a⁻¹ ^ n * (a * b) ^ n = ((List.range n).reverse.map fun j => a⁻¹ ^ j * b * a ^ j).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ← ih, pow_succ, pow_succ' (a * b)]
    generalize (a * b) ^ n = c
    rw [inv_pow]
    group
theorem norm_list_sum_le' {V : Type*} [SeminormedAddCommGroup V] (l : List V) :
    ‖l.sum‖ ≤ (l.map (‖·‖)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (by linarith)
theorem list_sum_map_range {V : Type*} [AddCommMonoid V] (f : ℕ → V) (n : ℕ) :
    ((List.range n).reverse.map f).sum = ∑ j ∈ Finset.range n, f j := by
  rw [List.map_reverse, List.sum_reverse]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
theorem prod_estimate : ∃ ε > 0, ∃ A ≥ 0, ∀ l : List E, (l.map (‖·‖)).sum ≤ ε →
    (l.map S.exp).prod ∈ S.chart.target ∧
      ‖S.chart.symm (l.map S.exp).prod - l.sum‖ ≤ A * (l.map (‖·‖)).sum ^ 2 := by
  obtain ⟨δ, hδ, K, hK⟩ := S.c11
  set A : ℝ := 2 * (|K| + 1) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min (δ / 4) A⁻¹, by positivity, A, hA0.le, fun l => ?_⟩
  induction l with
  | nil => intro _; simp [S.one_mem_target]
  | cons Z l ih =>
    intro hσ
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at hσ ⊢
    set σ' := (l.map (‖·‖)).sum with hσ'_def
    have hσ'0 : 0 ≤ σ' := List.sum_nonneg (by simp)
    have hZ0 := norm_nonneg Z
    have hσ' : σ' ≤ min (δ / 4) A⁻¹ := by linarith
    have hσ'δ : σ' ≤ δ / 4 := hσ'.trans (min_le_left _ _)
    have hσ'A : A * σ' ≤ 1 :=
      calc A * σ' ≤ A * A⁻¹ := by gcongr; exact hσ'.trans (min_le_right _ _)
        _ = 1 := mul_inv_cancel₀ hA0.ne'
    obtain ⟨hmem, hbd⟩ := ih hσ'
    set S' := S.chart.symm (l.map S.exp).prod with hS'_def
    have hS' : ‖S'‖ ≤ 2 * σ' := by
      have h1 : ‖S'‖ ≤ ‖S' - l.sum‖ + ‖l.sum‖ := by
        simpa using norm_add_le (S' - l.sum) l.sum
      have h2 := norm_list_sum_le' l
      have h3 : A * σ' ^ 2 ≤ σ' := by nlinarith
      linarith
    have hexpS' : S.exp S' = (l.map S.exp).prod := S.exp_symm hmem
    have hZδ : ‖Z‖ < δ := by
      have : ‖Z‖ ≤ δ / 4 := by linarith [min_le_left (δ / 4) A⁻¹]
      linarith
    have hS'δ : ‖S'‖ < δ := by linarith
    obtain ⟨h1, h2⟩ := hK Z S' hZδ hS'δ
    rw [← hexpS']
    refine ⟨h1, ?_⟩
    have h3 : ‖S.chart.symm (S.exp Z * S.exp S') - (Z + l.sum)‖ ≤
        ‖S.chart.symm (S.exp Z * S.exp S') - (Z + S')‖ + ‖S' - l.sum‖ := by
      rw [show S.chart.symm (S.exp Z * S.exp S') - (Z + l.sum) =
        (S.chart.symm (S.exp Z * S.exp S') - (Z + S')) + (S' - l.sum) by abel]
      exact norm_add_le _ _
    have h4 : K * ‖Z‖ * ‖S'‖ ≤ (|K| + 1) * ‖Z‖ * (2 * σ') := by
      have := le_abs_self K
      have := mul_nonneg hZ0 (norm_nonneg S')
      calc K * ‖Z‖ * ‖S'‖ ≤ (|K| + 1) * ‖Z‖ * ‖S'‖ := by
            rw [mul_assoc, mul_assoc]; gcongr; linarith
        _ ≤ (|K| + 1) * ‖Z‖ * (2 * σ') := by gcongr
    calc ‖S.chart.symm (S.exp Z * S.exp S') - (Z + l.sum)‖
        ≤ (|K| + 1) * ‖Z‖ * (2 * σ') + A * σ' ^ 2 := by linarith
      _ ≤ A * (‖Z‖ + σ') ^ 2 := by
          have hc : 0 ≤ |K| + 1 := by positivity
          rw [hA]
          nlinarith [mul_nonneg hc (mul_nonneg hZ0 hZ0), mul_nonneg hc (mul_nonneg hZ0 hσ'0)]
theorem mu_neg_self (W : E) : S.mu (-W) W = 0 := by
  rw [mu_def, exp_neg, inv_mul_cancel, symm_one]
variable [IsTopologicalGroup G] [FiniteDimensional ℝ E]
local instance : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
local instance completeSpaceOfFD' : CompleteSpace E := FiniteDimensional.complete ℝ E
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology Metric
open scoped ContDiff
namespace LocalExpStructure
variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : LocalExpStructure G E)
end LocalExpStructure
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
open scoped Pointwise
section EscNorm
variable {G : Type*} [Group G]
open Classical in
def escNorm (U : Set G) (g : G) : ℝ :=
  if h : ∃ n : ℕ, 1 ≤ n ∧ g ^ n ∉ U then ((Nat.find h : ℕ) : ℝ)⁻¹ else 0
variable {U V : Set G} {g : G}
theorem escNorm_cases (U : Set G) (g : G) :
    (escNorm U g = 0 ∧ ∀ n : ℕ, 1 ≤ n → g ^ n ∈ U) ∨
      ∃ m : ℕ, 1 ≤ m ∧ g ^ m ∉ U ∧ (∀ i : ℕ, 1 ≤ i → i < m → g ^ i ∈ U) ∧
        escNorm U g = (m : ℝ)⁻¹ := by
  classical
  by_cases h : ∃ n : ℕ, 1 ≤ n ∧ g ^ n ∉ U
  · right
    obtain ⟨h1, h2⟩ := Nat.find_spec h
    refine ⟨Nat.find h, h1, h2, fun i hi hlt => ?_, ?_⟩
    · by_contra hi'
      exact Nat.find_min h hlt ⟨hi, hi'⟩
    · simp only [escNorm, h, ↓reduceDIte]
  · left
    push Not at h
    have h' : ¬ ∃ n : ℕ, 1 ≤ n ∧ g ^ n ∉ U := by push Not; exact h
    refine ⟨?_, h⟩
    simp only [escNorm, h', ↓reduceDIte]
theorem escNorm_nonneg (U : Set G) (g : G) : 0 ≤ escNorm U g := by
  rcases escNorm_cases U g with ⟨h, -⟩ | ⟨m, -, -, -, h⟩
  · rw [h]
  · rw [h]; positivity
theorem escNorm_le_one (U : Set G) (g : G) : escNorm U g ≤ 1 := by
  rcases escNorm_cases U g with ⟨h, -⟩ | ⟨m, hm, -, -, h⟩
  · rw [h]; exact zero_le_one
  · rw [h]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hm)
theorem escNorm_le_iff {c : ℝ} (hc : 0 ≤ c) :
    escNorm U g ≤ c ↔ ∀ i : ℕ, 1 ≤ i → (i : ℝ) * c < 1 → g ^ i ∈ U := by
  rcases escNorm_cases U g with ⟨h, hall⟩ | ⟨m, hm, hgm, hlt, h⟩
  · rw [h]
    exact ⟨fun _ i hi _ => hall i hi, fun _ => hc⟩
  · rw [h]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    constructor
    · intro hle i hi hic
      refine hlt i hi ?_
      by_contra hmi
      push Not at hmi
      have h1 : (1 : ℝ) ≤ m * c := by
        rw [inv_le_iff_one_le_mul₀' hm'] at hle; exact hle
      have h2 : (m : ℝ) * c ≤ i * c := by gcongr
      linarith
    · intro hall
      by_contra hlt'
      push Not at hlt'
      apply hgm
      refine hall m hm ?_
      rw [← one_div, lt_div_iff₀ hm'] at hlt'
      linarith [mul_comm c (m : ℝ)]
theorem escNorm_le_inv_iff (n : ℕ) :
    escNorm U g ≤ ((n : ℝ) + 1)⁻¹ ↔ ∀ i ∈ Finset.Icc 1 n, g ^ i ∈ U := by
  rw [escNorm_le_iff (by positivity)]
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, ← div_eq_mul_inv, div_lt_one hn]
  constructor
  · rintro h ⟨hi, hin⟩; exact h hi (by exact_mod_cast Nat.lt_succ_of_le hin)
  · rintro h hi hin
    exact h ⟨hi, Nat.le_of_lt_succ (by exact_mod_cast hin)⟩
theorem pow_mem_of_mul_escNorm_lt {i : ℕ} (hi : 1 ≤ i) (h : (i : ℝ) * escNorm U g < 1) :
    g ^ i ∈ U :=
  (escNorm_le_iff (escNorm_nonneg U g)).1 le_rfl i hi h
theorem inv_le_escNorm_of_pow_notMem {q : ℕ} (hq : 1 ≤ q) (h : g ^ q ∉ U) :
    (q : ℝ)⁻¹ ≤ escNorm U g := by
  by_contra hlt
  push Not at hlt
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  apply h
  refine pow_mem_of_mul_escNorm_lt hq ?_
  rw [← one_div, lt_div_iff₀ hq'] at hlt
  linarith [mul_comm (escNorm U g) (q : ℝ)]
theorem escNorm_eq_one_of_notMem (h : g ∉ U) : escNorm U g = 1 :=
  le_antisymm (escNorm_le_one U g) (by
    simpa using inv_le_escNorm_of_pow_notMem (q := 1) le_rfl (by simpa using h))
theorem mem_of_escNorm_lt_one (h : escNorm U g < 1) : g ∈ U := by
  simpa using pow_mem_of_mul_escNorm_lt (U := U) (g := g) (i := 1) le_rfl (by simpa using h)
theorem escNorm_of_forall_pow_mem (h : ∀ n : ℕ, 1 ≤ n → g ^ n ∈ U) : escNorm U g = 0 :=
  le_antisymm ((escNorm_le_iff le_rfl).2 fun i hi _ => h i hi) (escNorm_nonneg U g)
theorem escNorm_one (h : (1 : G) ∈ U) : escNorm U (1 : G) = 0 :=
  escNorm_of_forall_pow_mem fun n _ => by simpa using h
theorem escNorm_anti (h : U ⊆ V) (g : G) : escNorm V g ≤ escNorm U g :=
  (escNorm_le_iff (escNorm_nonneg U g)).2 fun _ hi hic => h (pow_mem_of_mul_escNorm_lt hi hic)
theorem escNorm_inv_le (hU : U⁻¹ = U) (g : G) : escNorm U g⁻¹ ≤ escNorm U g := by
  refine (escNorm_le_iff (escNorm_nonneg U g)).2 fun i hi hic => ?_
  have h := pow_mem_of_mul_escNorm_lt hi hic
  rw [inv_pow, ← Set.mem_inv, hU]
  simpa using h
theorem escNorm_inv (hU : U⁻¹ = U) (g : G) : escNorm U g⁻¹ = escNorm U g :=
  le_antisymm (escNorm_inv_le hU g) (by simpa using escNorm_inv_le hU g⁻¹)
theorem le_mul_escNorm_add {f A c : ℝ} (hA : 0 ≤ A)
    (h : ∀ n : ℕ, 1 ≤ n → (∀ i : ℕ, 1 ≤ i → i < n → g ^ i ∈ U) → f ≤ A / n + c) :
    f ≤ A * escNorm U g + c := by
  rcases escNorm_cases U g with ⟨he, hall⟩ | ⟨m, hm, -, hlt, he⟩
  · rw [he, mul_zero, zero_add]
    by_contra hfc
    push Not at hfc
    obtain ⟨n, hn⟩ := exists_nat_gt (A / (f - c))
    have hfc' : 0 < f - c := by linarith
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hA hfc'.le) hn
    have hn1 : 1 ≤ n := by exact_mod_cast hn0
    have h1 := h n hn1 fun i hi _ => hall i hi
    rw [div_lt_iff₀ hfc'] at hn
    have h2 : A / n < f - c := by rw [div_lt_iff₀ hn0]; linarith
    linarith
  · rw [he, ← div_eq_mul_inv]
    exact h m hm hlt
theorem escNorm_lt_iff {c : ℝ} (hc : 0 < c) :
    escNorm U g < c ↔ ∀ i : ℕ, 1 ≤ i → (i : ℝ) * c ≤ 1 → g ^ i ∈ U := by
  rcases escNorm_cases U g with ⟨h, hall⟩ | ⟨m, hm, hgm, hlt, h⟩
  · rw [h]
    exact ⟨fun _ i hi _ => hall i hi, fun _ => hc⟩
  · rw [h]
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    rw [inv_lt_iff_one_lt_mul₀' hm']
    constructor
    · intro hlt1 i hi hic
      refine hlt i hi ?_
      by_contra hmi
      push Not at hmi
      have h2 : (m : ℝ) * c ≤ i * c := by gcongr
      linarith
    · intro hall
      by_contra hle
      push Not at hle
      exact hgm (hall m hm hle)
section Topology
variable [TopologicalSpace G] [ContinuousMul G]
theorem setOf_escNorm_le_mem_nhds (hU : U ∈ 𝓝 (1 : G)) {c : ℝ} (hc : 0 < c) :
    {g : G | escNorm U g ≤ c} ∈ 𝓝 (1 : G) := by
  have hev : ∀ᶠ g in 𝓝 (1 : G), ∀ i ∈ Finset.range (⌊c⁻¹⌋₊ + 1), g ^ i ∈ U := by
    rw [Finset.eventually_all]
    intro i _
    have ht : Tendsto (fun g : G => g ^ i) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_pow i).tendsto (1 : G)
    exact ht hU
  filter_upwards [hev] with g hg
  show escNorm U g ≤ c
  rw [escNorm_le_iff hc.le]
  intro i _ hic
  refine hg i (Finset.mem_range.2 (Nat.lt_succ_of_le ?_))
  rw [Nat.le_floor_iff (inv_nonneg.2 hc.le), ← one_div, le_div_iff₀ hc]
  exact hic.le
end Topology
end EscNorm
structure NSSBase (G : Type*) [Group G] [TopologicalSpace G] where
  Ub : Set G
  isOpen : IsOpen Ub
  one_mem : (1 : G) ∈ Ub
  inv_eq : Ub⁻¹ = Ub
  isCompact_closure : IsCompact (closure Ub)
  pow_closed : ∀ g : G, (∀ n : ℕ, g ^ n ∈ closure Ub) → g = 1
theorem exists_nssBase {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (h : NoSmallSubgroups G) : Nonempty (NSSBase G) := by
  obtain ⟨W, hW, hWS⟩ := h
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds hW
  set V : Set G := interior K ∩ (interior K)⁻¹ with hV
  have hVo : IsOpen V := isOpen_interior.inter isOpen_interior.inv
  have h1K : (1 : G) ∈ interior K := mem_interior_iff_mem_nhds.2 hK
  have h1 : (1 : G) ∈ V := ⟨h1K, by simpa using h1K⟩
  have hVinv : V⁻¹ = V := by
    rw [hV, Set.inter_inv, inv_inv, Set.inter_comm]
  have hVK : closure V ⊆ K :=
    closure_minimal (Set.inter_subset_left.trans interior_subset) hKc.isClosed
  refine ⟨⟨V, hVo, h1, hVinv, hKc.of_isClosed_subset isClosed_closure hVK, fun g hg => ?_⟩⟩
  have hsub : (Subgroup.zpowers g : Set G) ⊆ W := by
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    apply hKW
    apply hVK
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hg n
    · have h' : (g ^ n)⁻¹ ∈ (closure V)⁻¹ := by simpa using hg n
      rw [inv_closure, hVinv] at h'
      simpa using h'
  exact Subgroup.zpowers_eq_bot.1 (hWS _ hsub)
namespace NSSBase
variable {G : Type*} [Group G] [TopologicalSpace G] (B : NSSBase G)
theorem one_mem_closure : (1 : G) ∈ closure B.Ub := subset_closure B.one_mem
theorem mem_nhds : B.Ub ∈ 𝓝 (1 : G) := B.isOpen.mem_nhds B.one_mem
theorem eq_one_of_escNorm_eq_zero {U : Set G} (hU : U ⊆ B.Ub) {g : G} (h : escNorm U g = 0) :
    g = 1 := by
  apply B.pow_closed
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using B.one_mem_closure
  · exact subset_closure (hU (pow_mem_of_mul_escNorm_lt hn (by rw [h]; simp)))
theorem escNorm_pos {U : Set G} (hU : U ⊆ B.Ub) {g : G} (hg : g ≠ 1) : 0 < escNorm U g :=
  (escNorm_nonneg U g).lt_of_ne fun h => hg (B.eq_one_of_escNorm_eq_zero hU h.symm)
variable [IsTopologicalGroup G]
theorem exists_pow_mem {U V : Set G} (hU : U ⊆ B.Ub) (hV : V ∈ 𝓝 (1 : G)) :
    ∃ m : ℕ, ∀ g : G, (∀ i : ℕ, 1 ≤ i → i ≤ m → g ^ i ∈ U) → g ∈ V := by
  by_contra hcon
  push Not at hcon
  choose x hxU hxV using hcon
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hatTop : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  have hle : (↑(𝒰.map x) : Filter G) ≤ 𝓟 (closure B.Ub) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    filter_upwards [hatTop (eventually_ge_atTop 1)] with m hm
    exact subset_closure (hU (by simpa using hxU m 1 le_rfl hm))
  obtain ⟨y, -, hy⟩ := B.isCompact_closure.ultrafilter_le_nhds _ hle
  have hy' : Tendsto x 𝒰 (𝓝 y) := by rwa [Ultrafilter.coe_map] at hy
  have hpow : ∀ n : ℕ, y ^ n ∈ closure B.Ub := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using B.one_mem_closure
    · refine closure_mono hU (mem_closure_of_tendsto (hy'.pow n) ?_)
      filter_upwards [hatTop (eventually_ge_atTop n)] with m hm using hxU m n hn hm
  have hy1 : y = 1 := B.pow_closed y hpow
  have hyV : y ∈ closure (interior V)ᶜ :=
    mem_closure_of_tendsto hy' (Eventually.of_forall fun m h => hxV m (interior_subset h))
  rw [isOpen_interior.isClosed_compl.closure_eq, hy1] at hyV
  exact hyV (mem_interior_iff_mem_nhds.2 hV)
theorem exists_pow_mem' {U V : Set G} (hU : U ⊆ B.Ub) (hV : V ∈ 𝓝 (1 : G)) :
    ∃ m : ℕ, ∀ g : G, (∀ i ∈ Finset.Icc 1 m, g ^ i ∈ U) → g ∈ V := by
  obtain ⟨m, hm⟩ := B.exists_pow_mem hU hV
  exact ⟨m, fun g hg => hm g fun i hi him => hg i (Finset.mem_Icc.2 ⟨hi, him⟩)⟩
theorem escNorm_le {U U' : Set G} (hU : U ⊆ B.Ub) (hU' : U' ∈ 𝓝 (1 : G)) :
    ∃ c ≥ (1 : ℝ), ∀ g : G, escNorm U' g ≤ c * escNorm U g := by
  obtain ⟨m, hm⟩ := B.exists_pow_mem hU hU'
  refine ⟨(m : ℝ) + 1, by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], fun g => ?_⟩
  have he := escNorm_nonneg U g
  rw [escNorm_le_iff (by positivity)]
  intro j hj hjc
  apply hm
  intro i hi him
  rw [← pow_mul]
  refine pow_mem_of_mul_escNorm_lt (Nat.one_le_iff_ne_zero.2 (by positivity)) ?_
  have hi' : (i : ℝ) ≤ m + 1 := by
    have : (i : ℝ) ≤ m := by exact_mod_cast him
    linarith
  calc ((j * i : ℕ) : ℝ) * escNorm U g = j * (i * escNorm U g) := by push_cast; ring
    _ ≤ j * ((m + 1) * escNorm U g) := by gcongr
    _ = j * ((m + 1) * escNorm U g) := rfl
    _ < 1 := by linarith
end NSSBase
end HSFormal.GY
end
end
section
namespace HSFormal.GY
open MeasureTheory Set Filter Topology Function
open scoped ENNReal Pointwise
section Generic
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
theorem abs_integral_le_mul_measure {F : α → ℝ} {S : Set α} {c : ℝ} (hμS : μ S ≠ ∞)
    (hF : ∀ y ∈ S, |F y| ≤ c) (h0 : ∀ y ∉ S, F y = 0) :
    |∫ y, F y ∂μ| ≤ c * (μ S).toReal := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0, ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hμS.lt_top fun y hy => by
    rw [Real.norm_eq_abs]; exact hF y hy
theorem integrable_of_bdd_of_notMem_eq_zero {f : α → ℝ} {S : Set α} {a : ℝ}
    (hf : Measurable f) (hb : ∀ y, |f y| ≤ a) (hμS : μ S ≠ ∞) (h0 : ∀ y ∉ S, f y = 0) :
    Integrable f μ :=
  (Measure.integrableOn_of_bounded (M := a) hμS hf.aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
    ).integrable_of_forall_notMem_eq_zero h0
end Generic
section Diff
variable {G : Type*} [Group G]
def ldiff (g : G) (f : G → ℝ) : G → ℝ := fun x => f x - f (g⁻¹ * x)
@[simp] theorem ldiff_apply (g : G) (f : G → ℝ) (x : G) : ldiff g f x = f x - f (g⁻¹ * x) := rfl
@[simp] theorem ldiff_one (f : G → ℝ) : ldiff 1 f = 0 := by
  ext x; simp [ldiff]
theorem ldiff_eq_zero_of_notMem {f : G → ℝ} {S : Set G} (hS : ∀ y ∉ S, f y = 0) {g y : G}
    (h1 : y ∉ S) (h2 : y ∉ g • S) : ldiff g f y = 0 := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at h2
  simp [hS y h1, hS _ h2]
theorem ldiff_mul_apply (g h : G) (f : G → ℝ) (x : G) :
    ldiff (g * h) f x = ldiff g f x + ldiff h f (g⁻¹ * x) := by
  simp only [ldiff, mul_inv_rev, mul_assoc]; ring
theorem ldiff_inv_apply (g : G) (f : G → ℝ) (x : G) :
    ldiff g⁻¹ f x = -ldiff g f (g * x) := by
  simp [ldiff]
theorem ldiff_sub (g : G) (f₁ f₂ : G → ℝ) : ldiff g (f₁ - f₂) = ldiff g f₁ - ldiff g f₂ := by
  ext x; simp [ldiff]; ring
theorem ldiff_pow_apply_eq_sum (g : G) (f : G → ℝ) (n : ℕ) (x : G) :
    ldiff (g ^ n) f x = ∑ i ∈ Finset.range n, ldiff g f ((g ^ i)⁻¹ * x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ldiff_mul_apply, ih, Finset.sum_range_succ]
theorem ldiff_pow_apply (g : G) (f : G → ℝ) (n : ℕ) (x : G) :
    ldiff (g ^ n) f x
      = n * ldiff g f x - ∑ i ∈ Finset.Ico 1 n, ldiff (g ^ i) (ldiff g f) x := by
  have h1 : ∑ i ∈ Finset.range n, ldiff (g ^ i) (ldiff g f) x
      = ∑ i ∈ Finset.Ico 1 n, ldiff (g ^ i) (ldiff g f) x := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn]; simp
  rw [← h1, ldiff_pow_apply_eq_sum]
  simp only [ldiff_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring
theorem ldiff_commutator_apply (g h : G) (f : G → ℝ) (x : G) :
    ldiff (g⁻¹ * h⁻¹ * g * h) f (g⁻¹ * h⁻¹ * x)
      = ldiff h (ldiff g f) x - ldiff g (ldiff h f) x := by
  have e1 : (g⁻¹ * h⁻¹ * g * h)⁻¹ * (g⁻¹ * h⁻¹ * x) = h⁻¹ * g⁻¹ * x := by group
  rw [ldiff_apply, e1]
  simp only [ldiff_apply, mul_assoc]
  ring
end Diff
section TNorm
variable {G : Type*} [Group G]
noncomputable def tnorm (φ : G → ℝ) (g : G) : ℝ := ⨆ x, |ldiff g φ x|
variable {φ : G → ℝ} {B : ℝ}
theorem tnorm_def (φ : G → ℝ) (g : G) : tnorm φ g = ⨆ x, |ldiff g φ x| := rfl
theorem abs_ldiff_le (hB : ∀ x, |φ x| ≤ B) (g x : G) : |ldiff g φ x| ≤ 2 * B := by
  rw [ldiff_apply]
  linarith [abs_sub (φ x) (φ (g⁻¹ * x)), hB x, hB (g⁻¹ * x)]
theorem bddAbove_ldiff (hB : ∀ x, |φ x| ≤ B) (g : G) :
    BddAbove (range fun x => |ldiff g φ x|) :=
  ⟨2 * B, by rintro _ ⟨x, rfl⟩; exact abs_ldiff_le hB g x⟩
theorem abs_ldiff_le_tnorm (hB : ∀ x, |φ x| ≤ B) (g x : G) : |ldiff g φ x| ≤ tnorm φ g :=
  le_ciSup (bddAbove_ldiff hB g) x
theorem tnorm_le {g : G} {c : ℝ} (h : ∀ x, |ldiff g φ x| ≤ c) : tnorm φ g ≤ c :=
  ciSup_le h
theorem tnorm_nonneg (φ : G → ℝ) (g : G) : 0 ≤ tnorm φ g :=
  Real.iSup_nonneg fun _ => abs_nonneg _
@[simp] theorem tnorm_one (φ : G → ℝ) : tnorm φ 1 = 0 :=
  le_antisymm (tnorm_le fun x => by simp) (tnorm_nonneg φ 1)
theorem tnorm_le_two_mul (hB : ∀ x, |φ x| ≤ B) (g : G) : tnorm φ g ≤ 2 * B :=
  tnorm_le (abs_ldiff_le hB g)
theorem tnorm_mul_le (hB : ∀ x, |φ x| ≤ B) (g h : G) :
    tnorm φ (g * h) ≤ tnorm φ g + tnorm φ h :=
  tnorm_le fun x => by
    rw [ldiff_mul_apply]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_ldiff_le_tnorm hB g x) (abs_ldiff_le_tnorm hB h _))
theorem tnorm_le_of_nonneg_of_le (h0 : ∀ x, 0 ≤ φ x) (hB : ∀ x, φ x ≤ B) (g : G) :
    tnorm φ g ≤ B :=
  tnorm_le fun x => by
    rw [ldiff_apply, abs_le]
    constructor <;> linarith [h0 x, hB x, h0 (g⁻¹ * x), hB (g⁻¹ * x)]
theorem tnorm_list_prod_le (hB : ∀ x, |φ x| ≤ B) (l : List G) :
    tnorm φ l.prod ≤ (l.map (tnorm φ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    exact (tnorm_mul_le hB a l.prod).trans (add_le_add le_rfl ih)
theorem tnorm_inv (hB : ∀ x, |φ x| ≤ B) (g : G) : tnorm φ g⁻¹ = tnorm φ g := by
  apply le_antisymm
  · exact tnorm_le fun x => by
      rw [ldiff_inv_apply, abs_neg]; exact abs_ldiff_le_tnorm hB g _
  · exact tnorm_le fun x => by
      have := ldiff_inv_apply g⁻¹ φ x
      rw [inv_inv] at this
      rw [this, abs_neg]; exact abs_ldiff_le_tnorm hB g⁻¹ _
theorem tnorm_pow_le (hB : ∀ x, |φ x| ≤ B) (g : G) (n : ℕ) :
    tnorm φ (g ^ n) ≤ n * tnorm φ g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    calc tnorm φ (g ^ n * g) ≤ tnorm φ (g ^ n) + tnorm φ g := tnorm_mul_le hB _ _
      _ ≤ n * tnorm φ g + tnorm φ g := by linarith
      _ = (n + 1 : ℕ) * tnorm φ g := by push_cast; ring
theorem abs_ldiff_ldiff_le_tnorm (hB : ∀ x, |φ x| ≤ B) (g k x : G) :
    |ldiff k (ldiff g φ) x| ≤ tnorm (ldiff g φ) k :=
  abs_ldiff_le_tnorm (abs_ldiff_le hB g) k x
theorem tnorm_pow_ge (hB : ∀ x, |φ x| ≤ B) (g : G) (n : ℕ) :
    n * tnorm φ g ≤ tnorm φ (g ^ n) + ∑ i ∈ Finset.Ico 1 n, tnorm (ldiff g φ) (g ^ i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← le_div_iff₀' hn']
  refine tnorm_le fun x => ?_
  rw [le_div_iff₀' hn', ← abs_of_pos hn', ← abs_mul]
  have key := ldiff_pow_apply g φ n x
  have : (n : ℝ) * ldiff g φ x
      = ldiff (g ^ n) φ x + ∑ i ∈ Finset.Ico 1 n, ldiff (g ^ i) (ldiff g φ) x := by
    linarith
  rw [this]
  refine (abs_add_le _ _).trans (add_le_add (abs_ldiff_le_tnorm hB _ x) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact abs_ldiff_ldiff_le_tnorm hB g _ x
theorem tnorm_pow_ge_of_le (hB : ∀ x, |φ x| ≤ B) (g : G) (n : ℕ) {c : ℝ}
    (hc : ∀ i ∈ Finset.Ico 1 n, ∀ x, |ldiff (g ^ i) (ldiff g φ) x| ≤ c) :
    n * tnorm φ g ≤ tnorm φ (g ^ n) + ((n - 1 : ℕ) : ℝ) * c := by
  refine (tnorm_pow_ge hB g n).trans (add_le_add le_rfl ?_)
  have := Finset.sum_le_card_nsmul (Finset.Ico 1 n) (fun i => tnorm (ldiff g φ) (g ^ i)) c
    fun i hi => tnorm_le (hc i hi)
  simpa [Nat.card_Ico, nsmul_eq_mul] using this
theorem tnorm_commutator_le (hB : ∀ x, |φ x| ≤ B) (g h : G) :
    tnorm φ (g⁻¹ * h⁻¹ * g * h) ≤ tnorm (ldiff g φ) h + tnorm (ldiff h φ) g :=
  tnorm_le fun z => by
    have := ldiff_commutator_apply g h φ (h * g * z)
    have e : g⁻¹ * h⁻¹ * (h * g * z) = z := by group
    rw [e] at this
    rw [this]
    exact (abs_sub _ _).trans
      (add_le_add (abs_ldiff_ldiff_le_tnorm hB g h _) (abs_ldiff_ldiff_le_tnorm hB h g _))
theorem abs_tnorm_sub_tnorm_le (hB : ∀ x, |φ x| ≤ B) (g h : G) :
    |tnorm φ g - tnorm φ h| ≤ tnorm φ (g⁻¹ * h) := by
  have h1 := tnorm_mul_le hB g (g⁻¹ * h)
  have h2 := tnorm_mul_le hB h (h⁻¹ * g)
  rw [mul_inv_cancel_left] at h1 h2
  have h3 : tnorm φ (h⁻¹ * g) = tnorm φ (g⁻¹ * h) := by
    rw [← tnorm_inv hB (g⁻¹ * h), mul_inv_rev, inv_inv]
  rw [abs_le]; constructor <;> linarith
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem continuous_of_tendsto_tnorm (hB : ∀ x, |φ x| ≤ B)
    (h1 : Tendsto (tnorm φ) (𝓝 1) (𝓝 0)) : Continuous φ := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have ht : Tendsto (fun x => x₀ * x⁻¹) (𝓝 x₀) (𝓝 1) := by
    have := (continuous_const.mul continuous_inv).tendsto x₀ (f := fun x : G => x₀ * x⁻¹)
    simpa using this
  have h2 := h1.comp ht
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) h2
  have := abs_ldiff_le_tnorm hB (x₀ * x⁻¹) x₀
  rw [ldiff_apply, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] at this
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact this
theorem tendsto_tnorm_nhds_one (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (tnorm φ) (𝓝 1) (𝓝 0) := by
  set K := tsupport φ
  have key : ∀ ε > 0, ∀ᶠ g in 𝓝 (1 : G), ∀ x, |ldiff g φ x| < ε := by
    intro ε hε
    have P1 : ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ K, |φ (g⁻¹ * y) - φ y| < ε := by
      refine hc.eventually_forall_of_forall_eventually fun y _ => ?_
      have hcont : Continuous fun z : G × G => |φ (z.1⁻¹ * z.2) - φ z.2| := by fun_prop
      exact (hcont.tendsto (1, y)).eventually_lt_const (by simpa using hε)
    have P2 : ∀ᶠ g in 𝓝 (1 : G), ∀ y ∈ K, |φ (g * y) - φ y| < ε := by
      refine hc.eventually_forall_of_forall_eventually fun y _ => ?_
      have hcont : Continuous fun z : G × G => |φ (z.1 * z.2) - φ z.2| := by fun_prop
      exact (hcont.tendsto (1, y)).eventually_lt_const (by simpa using hε)
    filter_upwards [P1, P2] with g h1 h2 x
    rw [ldiff_apply]
    by_cases hx : x ∈ K
    · rw [abs_sub_comm]; exact h1 x hx
    by_cases hy : g⁻¹ * x ∈ K
    · have := h2 _ hy
      rwa [mul_inv_cancel_left] at this
    rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hy]
    simpa using hε
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [key (ε / 2) (half_pos hε)] with g hg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tnorm_nonneg φ g)]
  exact (tnorm_le fun x => (hg x).le).trans_lt (half_lt_self hε)
end TNorm
section Conv
variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G} {ψ η : G → ℝ}
noncomputable def conv (μ : Measure G) (ψ η : G → ℝ) (x : G) : ℝ := ∫ y, ψ y * η (y⁻¹ * x) ∂μ
theorem conv_apply (μ : Measure G) (ψ η : G → ℝ) (x : G) :
    conv μ ψ η x = ∫ y, ψ y * η (y⁻¹ * x) ∂μ := rfl
theorem conv_mul_right (μ : Measure G) (ψ η : G → ℝ) (x h : G) :
    conv μ ψ η (x * h) = conv μ ψ (fun z => η (z * h)) x := by
  simp only [conv_apply, mul_assoc]
theorem exists_ne_zero_of_conv_ne_zero {x : G} (h : conv μ ψ η x ≠ 0) :
    ∃ y, ψ y ≠ 0 ∧ η (y⁻¹ * x) ≠ 0 := by
  by_contra hne
  push Not at hne
  apply h
  rw [conv_apply]
  have : (fun y => ψ y * η (y⁻¹ * x)) = fun _ => 0 := by
    ext y
    by_cases hy : ψ y = 0
    · simp [hy]
    · simp [hne y hy]
  rw [this, integral_zero]
theorem support_conv_subset : support (conv μ ψ η) ⊆ support ψ * support η := by
  intro x hx
  obtain ⟨y, hy, hy'⟩ := exists_ne_zero_of_conv_ne_zero hx
  exact ⟨y, hy, y⁻¹ * x, hy', mul_inv_cancel_left y x⟩
theorem mem_mul_of_conv_ne_zero {S T : Set G} (hS : support ψ ⊆ S) (hT : support η ⊆ T)
    {x : G} (h : conv μ ψ η x ≠ 0) : x ∈ S * T :=
  mul_subset_mul hS hT (support_conv_subset h)
theorem conv_nonneg (hψ : ∀ y, 0 ≤ ψ y) (hη : ∀ z, 0 ≤ η z) (x : G) : 0 ≤ conv μ ψ η x :=
  integral_nonneg fun y => mul_nonneg (hψ y) (hη _)
theorem abs_conv_le {S : Set G} {a b : ℝ} (hμS : μ S ≠ ∞) (hψ : ∀ y ∈ S, |ψ y| ≤ a)
    (hψS : ∀ y ∉ S, ψ y = 0) (hη : ∀ z, |η z| ≤ b) (x : G) :
    |conv μ ψ η x| ≤ a * b * (μ S).toReal := by
  refine abs_integral_le_mul_measure hμS (fun y hy => ?_) (fun y hy => by simp [hψS y hy])
  rw [abs_mul]
  exact mul_le_mul (hψ y hy) (hη _) (abs_nonneg _) ((abs_nonneg _).trans (hψ y hy))
theorem conv_le {S : Set G} {a b : ℝ} (hμS : μ S ≠ ∞) (hψ : ∀ y ∈ S, |ψ y| ≤ a)
    (hψS : ∀ y ∉ S, ψ y = 0) (hη : ∀ z, |η z| ≤ b) (x : G) :
    conv μ ψ η x ≤ a * b * (μ S).toReal :=
  (le_abs_self _).trans (abs_conv_le hμS hψ hψS hη x)
theorem abs_conv_le_integral {b : ℝ} (hψ : Integrable ψ μ) (hη : ∀ z, |η z| ≤ b) (x : G) :
    |conv μ ψ η x| ≤ (∫ y, |ψ y| ∂μ) * b := by
  rw [← integral_mul_const, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hψ.abs.mul_const b) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hη _) (abs_nonneg _)
variable [MeasurableMul G]
theorem integrable_ldiff [μ.IsMulLeftInvariant] (hψ : Integrable ψ μ) (g : G) :
    Integrable (ldiff g ψ) μ :=
  hψ.sub (hψ.comp_mul_left g⁻¹)
theorem measurable_ldiff {f : G → ℝ} (hf : Measurable f) (g : G) : Measurable (ldiff g f) :=
  hf.sub (hf.comp (measurable_const_mul g⁻¹))
theorem measure_smul_set [μ.IsMulLeftInvariant] (g : G) (S : Set G) : μ (g • S) = μ S := by
  rw [← Set.preimage_smul_inv, ← measure_preimage_mul μ g⁻¹ S]
  rfl
theorem conv_comp_mul_left [μ.IsMulLeftInvariant] (g x : G) :
    conv μ (fun y => ψ (g * y)) η x = conv μ ψ η (g * x) := by
  rw [conv_apply, conv_apply,
    ← integral_mul_left_eq_self (fun y => ψ y * η (y⁻¹ * (g * x))) g]
  congr 1; ext y
  congr 2; group
variable [MeasurableInv G]
theorem integrable_conv_integrand {b : ℝ} (hψ : Integrable ψ μ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) (x : G) : Integrable (fun y => ψ y * η (y⁻¹ * x)) μ :=
  hψ.mul_bdd (hη.comp (measurable_inv.mul_const x)).aestronglyMeasurable
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hηb _)
theorem le_conv {U : Set G} {b c : ℝ} (hU : MeasurableSet U) (hψ : Integrable ψ μ)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (hψ0 : ∀ y, 0 ≤ ψ y) (hη0 : ∀ z, 0 ≤ η z)
    {x : G} (hc : ∀ y ∈ U, c ≤ ψ y * η (y⁻¹ * x)) : c * (μ U).toReal ≤ conv μ ψ η x := by
  by_cases hμU : μ U = ∞
  · simpa [hμU] using conv_nonneg hψ0 hη0 x
  have hi := integrable_conv_integrand hψ hη hηb x
  calc c * (μ U).toReal ≤ ∫ y in U, ψ y * η (y⁻¹ * x) ∂μ :=
        setIntegral_ge_of_const_le_real hU hμU hc hi.integrableOn
    _ ≤ conv μ ψ η x :=
        setIntegral_le_integral hi (Eventually.of_forall fun y => mul_nonneg (hψ0 y) (hη0 _))
theorem conv_sub_left {b : ℝ} {ψ₁ ψ₂ : G → ℝ} (hψ₁ : Integrable ψ₁ μ) (hψ₂ : Integrable ψ₂ μ)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (x : G) :
    conv μ (ψ₁ - ψ₂) η x = conv μ ψ₁ η x - conv μ ψ₂ η x := by
  simp only [conv_apply, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_conv_integrand hψ₁ hη hηb x)
    (integrable_conv_integrand hψ₂ hη hηb x)
theorem conv_sub_right {b₁ b₂ : ℝ} {η₁ η₂ : G → ℝ} (hψ : Integrable ψ μ)
    (hη₁ : Measurable η₁) (hη₁b : ∀ z, |η₁ z| ≤ b₁) (hη₂ : Measurable η₂)
    (hη₂b : ∀ z, |η₂ z| ≤ b₂) (x : G) :
    conv μ ψ (η₁ - η₂) x = conv μ ψ η₁ x - conv μ ψ η₂ x := by
  simp only [conv_apply, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_conv_integrand hψ hη₁ hη₁b x)
    (integrable_conv_integrand hψ hη₂ hη₂b x)
theorem ldiff_conv [μ.IsMulLeftInvariant] {b : ℝ} (hψ : Integrable ψ μ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) (g : G) : ldiff g (conv μ ψ η) = conv μ (ldiff g ψ) η := by
  ext x
  have h := conv_sub_left hψ (hψ.comp_mul_left g⁻¹) hη hηb x
  rw [conv_comp_mul_left] at h
  rw [ldiff_apply, ← h]
  rfl
theorem ldiff_ldiff_conv [μ.IsMulLeftInvariant] {b : ℝ} (hψ : Integrable ψ μ)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (g k x : G) :
    ldiff k (ldiff g (conv μ ψ η)) x
      = ∫ y, ldiff g ψ y * ldiff (y⁻¹ * k * y) η (y⁻¹ * x) ∂μ := by
  rw [ldiff_conv hψ hη hηb g, ldiff_apply, conv_apply, conv_apply,
    ← integral_sub (integrable_conv_integrand (integrable_ldiff hψ g) hη hηb x)
      (integrable_conv_integrand (integrable_ldiff hψ g) hη hηb (k⁻¹ * x))]
  congr 1; ext y
  have e : (y⁻¹ * k * y)⁻¹ * (y⁻¹ * x) = y⁻¹ * (k⁻¹ * x) := by group
  simp only [ldiff_apply]
  rw [e, mul_sub]
theorem tnorm_conv_le [μ.IsMulLeftInvariant] {S : Set G} {a b : ℝ} (hμS : μ S ≠ ∞)
    (hψ : Measurable ψ) (hψb : ∀ y, |ψ y| ≤ a) (hψS : ∀ y ∉ S, ψ y = 0)
    (hη : Measurable η) (hηb : ∀ z, |η z| ≤ b) (g : G) :
    tnorm (conv μ ψ η) g ≤ 2 * (μ S).toReal * b * tnorm ψ g := by
  have hψi : Integrable ψ μ := integrable_of_bdd_of_notMem_eq_zero hψ hψb hμS hψS
  set S' : Set G := S ∪ (fun y => g⁻¹ * y) ⁻¹' S
  have hS'le : μ S' ≤ μ S + μ S :=
    (measure_union_le _ _).trans (by rw [measure_preimage_mul])
  have hμS' : μ S' ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hμS, hμS⟩) hS'le
  have hS'real : (μ S').toReal ≤ 2 * (μ S).toReal := by
    rw [two_mul, ← ENNReal.toReal_add hμS hμS]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hμS, hμS⟩) hS'le
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hηb 1)
  refine tnorm_le fun x => ?_
  rw [ldiff_conv hψi hη hηb g]
  refine (abs_conv_le hμS' (fun y _ => abs_ldiff_le_tnorm hψb g y) (fun y hy => ?_) hηb x).trans ?_
  · simp only [S', mem_union, mem_preimage, not_or] at hy
    simp [hψS _ hy.1, hψS _ hy.2]
  · have := mul_le_mul_of_nonneg_left hS'real (mul_nonneg (tnorm_nonneg ψ g) hb0)
    linarith
theorem abs_conv_mul_right_sub_le {b : ℝ} (hψ : Integrable ψ μ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) (x h : G) :
    |conv μ ψ η (x * h) - conv μ ψ η x|
      ≤ (∫ y, |ψ y| ∂μ) * tnorm (fun z => η z⁻¹) h := by
  have hη' : ∀ z, |(fun z => η z⁻¹) z| ≤ b := fun z => hηb _
  rw [conv_mul_right, ← conv_sub_right (η₁ := fun z => η (z * h)) hψ
    (hη.comp (measurable_mul_const h)) (fun z => hηb _) hη hηb x]
  refine abs_conv_le_integral hψ (fun z => ?_) x
  have := abs_ldiff_le_tnorm hη' h z⁻¹
  simp only [ldiff_apply, inv_inv, mul_inv_rev] at this
  rw [Pi.sub_apply, abs_sub_comm]
  exact this
variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]
theorem tendsto_tnorm_conv [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {b : ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hη : Measurable η)
    (hηb : ∀ z, |η z| ≤ b) : Tendsto (tnorm (conv μ ψ η)) (𝓝 1) (𝓝 0) := by
  obtain ⟨a, ha⟩ := hψc.exists_bound_of_continuous hψ
  have hμS : μ (tsupport ψ) ≠ ∞ := hψc.measure_lt_top.ne
  have h0 : ∀ y ∉ tsupport ψ, ψ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hle := tnorm_conv_le (μ := μ) hμS hψ.measurable (fun y => ha y) h0 hη hηb
  have ht := (tendsto_tnorm_nhds_one hψ hψc).const_mul (2 * (μ (tsupport ψ)).toReal * b)
  rw [mul_zero] at ht
  exact squeeze_zero (fun g => tnorm_nonneg _ g) hle ht
end Conv
end HSFormal.GY
end
section
noncomputable section
namespace HSFormal.GY
open MeasureTheory Filter Topology Set
open scoped Pointwise ENNReal
namespace GleasonAux
section ListAux
variable {G : Type*}
theorem sum_map_nonneg {ν : G → ℝ} (hν : ∀ g, 0 ≤ ν g) (l : List G) : 0 ≤ (l.map ν).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact hν a
theorem le_sum_map_of_mem {ν : G → ℝ} (hν : ∀ g, 0 ≤ ν g) {l : List G} {a : G} (ha : a ∈ l) :
    ν a ≤ (l.map ν).sum :=
  List.single_le_sum (fun x hx => by obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx; exact hν b) _
    (List.mem_map_of_mem ha)
theorem length_mul_le_sum_map {ν : G → ℝ} {c : ℝ} (hν : ∀ g, c ≤ ν g) (l : List G) :
    (l.length : ℝ) * c ≤ (l.map ν).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    linarith [hν a]
theorem sum_map_add_const (ν : G → ℝ) (ε : ℝ) (l : List G) :
    (l.map fun g => ν g + ε).sum = (l.map ν).sum + l.length * ε := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring
theorem exists_nhds_list_prod_mem [Monoid G] [TopologicalSpace G] [ContinuousMul G] (L : ℕ)
    {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ W ∈ 𝓝 (1 : G), ∀ l : List G, (∀ h ∈ l, h ∈ W) → l.length ≤ L → l.prod ∈ V := by
  induction L generalizing V with
  | zero =>
    refine ⟨V, hV, fun l _ hl => ?_⟩
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl), List.prod_nil]
    exact mem_of_mem_nhds hV
  | succ L ih =>
    obtain ⟨V', hV'o, hV'1, hV'⟩ := exists_open_nhds_one_mul_subset hV
    obtain ⟨W, hW, hWl⟩ := ih (hV'o.mem_nhds hV'1)
    refine ⟨W ∩ V', inter_mem hW (hV'o.mem_nhds hV'1), fun l hl hlen => ?_⟩
    cases l with
    | nil => simpa using mem_of_mem_nhds hV
    | cons a l =>
      rw [List.prod_cons]
      apply hV'
      refine Set.mul_mem_mul (hl a (List.mem_cons.2 (Or.inl rfl))).2 ?_
      refine hWl l (fun h hh => (hl h (List.mem_cons.2 (Or.inr hh))).1) ?_
      simpa using hlen
end ListAux
section Bump
variable {G : Type*} [Group G]
def chainDist (ν : G → ℝ) (U : Set G) (x : G) : ℝ :=
  ⨅ l : {l : List G // l.prod⁻¹ * x ∈ U}, (l.1.map ν).sum
def bump (M : ℝ) (ν : G → ℝ) (U : Set G) (x : G) : ℝ := max (1 - M * chainDist ν U x) 0
variable {ν : G → ℝ} {U : Set G} {M : ℝ}
theorem chainDist_nonneg (hν : ∀ g, 0 ≤ ν g) (x : G) : 0 ≤ chainDist ν U x :=
  Real.iInf_nonneg fun l => sum_map_nonneg hν l.1
theorem bddBelow_chainDist (hν : ∀ g, 0 ≤ ν g) (x : G) :
    BddBelow (range fun l : {l : List G // l.prod⁻¹ * x ∈ U} => (l.1.map ν).sum) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact sum_map_nonneg hν l.1⟩
theorem chainDist_le (hν : ∀ g, 0 ≤ ν g) {x : G} (l : List G) (hl : l.prod⁻¹ * x ∈ U) :
    chainDist ν U x ≤ (l.map ν).sum :=
  ciInf_le (bddBelow_chainDist hν x) ⟨l, hl⟩
theorem chainDist_eq_zero (hν : ∀ g, 0 ≤ ν g) {x : G} (hx : x ∈ U) : chainDist ν U x = 0 :=
  le_antisymm (by simpa using chainDist_le hν (U := U) [] (by simpa using hx))
    (chainDist_nonneg hν x)
theorem nonempty_chain (h1 : (1 : G) ∈ U) (x : G) :
    Nonempty {l : List G // l.prod⁻¹ * x ∈ U} :=
  ⟨⟨[x], by simpa using h1⟩⟩
theorem chainDist_lt_iff (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) {x : G} {c : ℝ} :
    chainDist ν U x < c ↔ ∃ l : List G, l.prod⁻¹ * x ∈ U ∧ (l.map ν).sum < c := by
  have := nonempty_chain h1 x
  rw [chainDist, ciInf_lt_iff (bddBelow_chainDist hν x)]
  constructor
  · rintro ⟨l, hl⟩; exact ⟨l.1, l.2, hl⟩
  · rintro ⟨l, hl, hc⟩; exact ⟨⟨l, hl⟩, hc⟩
theorem chainDist_mul_le (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) (h x : G) :
    chainDist ν U (h * x) ≤ ν h + chainDist ν U x := by
  have := nonempty_chain h1 x
  rw [← sub_le_iff_le_add']
  refine le_ciInf fun l => ?_
  rw [sub_le_iff_le_add']
  have hmem : (h :: l.1).prod⁻¹ * (h * x) ∈ U := by
    simpa [List.prod_cons, mul_inv_rev, mul_assoc] using l.2
  simpa using chainDist_le hν (h :: l.1) hmem
theorem abs_chainDist_sub_le (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g)
    (h1 : (1 : G) ∈ U) (g x : G) :
    |chainDist ν U x - chainDist ν U (g⁻¹ * x)| ≤ ν g := by
  have a := chainDist_mul_le hν h1 g⁻¹ x
  have b := chainDist_mul_le hν h1 g (g⁻¹ * x)
  rw [mul_inv_cancel_left] at b
  rw [hsymm] at a
  rw [abs_le]; constructor <;> linarith
theorem bump_nonneg (x : G) : 0 ≤ bump M ν U x := le_max_right _ _
theorem bump_le_one (hM : 0 ≤ M) (hν : ∀ g, 0 ≤ ν g) (x : G) : bump M ν U x ≤ 1 :=
  max_le (by nlinarith [chainDist_nonneg hν (U := U) x]) zero_le_one
theorem abs_bump_le (hM : 0 ≤ M) (hν : ∀ g, 0 ≤ ν g) (x : G) : |bump M ν U x| ≤ 1 := by
  rw [abs_of_nonneg (bump_nonneg x)]; exact bump_le_one hM hν x
theorem bump_eq_one (hν : ∀ g, 0 ≤ ν g) {x : G} (hx : x ∈ U) : bump M ν U x = 1 := by
  simp [bump, chainDist_eq_zero hν hx]
theorem abs_ldiff_bump_le (hM : 0 ≤ M) (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g)
    (h1 : (1 : G) ∈ U) (g x : G) : |ldiff g (bump M ν U) x| ≤ M * ν g := by
  rw [ldiff_apply, bump, bump]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have e : 1 - M * chainDist ν U x - (1 - M * chainDist ν U (g⁻¹ * x))
      = -(M * (chainDist ν U x - chainDist ν U (g⁻¹ * x))) := by ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (abs_chainDist_sub_le hν hsymm h1 g x) hM
theorem exists_of_bump_ne_zero (hM : 0 < M) (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) {x : G}
    (hx : bump M ν U x ≠ 0) : ∃ l : List G, l.prod⁻¹ * x ∈ U ∧ M * (l.map ν).sum < 1 := by
  have h : M * chainDist ν U x < 1 := by
    by_contra h
    push Not at h
    exact hx (max_eq_right (by linarith))
  have h' : chainDist ν U x < 1 / M := by rw [lt_div_iff₀ hM]; linarith
  obtain ⟨l, hl, hs⟩ := (chainDist_lt_iff hν h1).1 h'
  exact ⟨l, hl, by rw [lt_div_iff₀ hM] at hs; linarith⟩
variable [TopologicalSpace G] [ContinuousMul G]
theorem isOpen_setOf_chainDist_lt (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) (hU : IsOpen U)
    (c : ℝ) : IsOpen {x | chainDist ν U x < c} := by
  have : {x | chainDist ν U x < c}
      = ⋃ l ∈ {l : List G | (l.map ν).sum < c}, (fun x => l.prod⁻¹ * x) ⁻¹' U := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, exists_prop,
      chainDist_lt_iff hν h1]
    exact ⟨fun ⟨l, h, h'⟩ => ⟨l, h', h⟩, fun ⟨l, h, h'⟩ => ⟨l, h', h⟩⟩
  rw [this]
  exact isOpen_biUnion fun l _ => hU.preimage (continuous_const_mul _)
theorem measurable_bump [MeasurableSpace G] [OpensMeasurableSpace G] (hM : 0 < M)
    (hν : ∀ g, 0 ≤ ν g) (h1 : (1 : G) ∈ U) (hU : IsOpen U) : Measurable (bump M ν U) := by
  refine measurable_of_Ioi fun t => IsOpen.measurableSet ?_
  rcases lt_or_ge t 0 with ht | ht
  · convert isOpen_univ
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
    exact ht.trans_le (bump_nonneg x)
  · have : bump M ν U ⁻¹' Set.Ioi t = {x | chainDist ν U x < (1 - t) / M} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, bump, lt_max_iff,
        lt_div_iff₀ hM]
      constructor
      · rintro (h | h)
        · linarith
        · linarith
      · intro h; left; linarith
    rw [this]
    exact isOpen_setOf_chainDist_lt hν h1 hU _
end Bump
end GleasonAux
open GleasonAux
structure GleasonData (G : Type*) [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) where
  B : NSSBase G
  U₀ : Set G
  U₁ : Set G
  U₂ : Set G
  L : ℕ
  m₄ : ℝ
  c₂ : ℝ
  isOpen_U₀ : IsOpen U₀
  one_mem_U₀ : (1 : G) ∈ U₀
  inv_U₀ : U₀⁻¹ = U₀
  S₄_sub : U₀ * U₀ * (U₀ * U₀) ⊆ B.Ub
  L_pos : 0 < L
  inv_U₁ : U₁⁻¹ = U₁
  prod_mem : ∀ l : List G, (∀ h ∈ l, h ∈ U₁) → l.length ≤ L → l.prod ∈ U₀
  U₂_sub : U₂ ⊆ U₀
  conj_mem : ∀ k ∈ U₂, ∀ y ∈ U₀ * (U₀ * U₀), y⁻¹ * k * y ∈ U₁
  m₄_nonneg : 0 ≤ m₄
  escNorm_le_m₄ : ∀ g, escNorm U₀ g ≤ m₄ * escNorm (U₀ * U₀ * (U₀ * U₀)) g
  c₂_nonneg : 0 ≤ c₂
  escNorm_le_c₂ : ∀ g, escNorm U₂ g ≤ c₂ * escNorm U₀ g
  L_large : m₄ / (μ U₀).toReal * (μ (U₀ * (U₀ * U₀))).toReal / L ≤ 1 / 2
namespace GleasonData
section Defs
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  (D : GleasonData G μ)
def ν (ε : ℝ) (g : G) : ℝ := escNorm D.U₀ g + ε
open Classical in
def ν₁ (g : G) : ℝ := if g ∈ D.U₁ then (D.L : ℝ)⁻¹ else 1
def ψ (M ε : ℝ) : G → ℝ := bump M (D.ν ε) D.U₀
def η : G → ℝ := bump 1 D.ν₁ D.U₀
def φ (M ε : ℝ) : G → ℝ := conv μ (D.ψ M ε) D.η
def a₀ : ℝ := (μ D.U₀).toReal
def b₃ : ℝ := (μ (D.U₀ * (D.U₀ * D.U₀))).toReal
def B₀ : ℝ := (μ (D.U₀ * D.U₀)).toReal
def Bc : ℝ := D.m₄ / D.a₀ * D.B₀ * D.c₂
def H13 (M ε : ℝ) : Prop := ∀ l : List G, escNorm D.U₀ l.prod ≤ M * (l.map (D.ν ε)).sum
theorem a₀_nonneg : 0 ≤ D.a₀ := ENNReal.toReal_nonneg
theorem b₃_nonneg : 0 ≤ D.b₃ := ENNReal.toReal_nonneg
theorem B₀_nonneg : 0 ≤ D.B₀ := ENNReal.toReal_nonneg
theorem Bc_nonneg : 0 ≤ D.Bc := by
  have := D.m₄_nonneg; have := D.a₀_nonneg; have := D.B₀_nonneg; have := D.c₂_nonneg
  unfold Bc; positivity
theorem L_large' : D.m₄ / D.a₀ * D.b₃ / D.L ≤ 1 / 2 := D.L_large
theorem one_mem_S₂ : (1 : G) ∈ D.U₀ * D.U₀ := ⟨1, D.one_mem_U₀, 1, D.one_mem_U₀, one_mul 1⟩
theorem S₂_sub_S₃ : D.U₀ * D.U₀ ⊆ D.U₀ * (D.U₀ * D.U₀) :=
  fun y hy => ⟨1, D.one_mem_U₀, y, hy, one_mul y⟩
theorem U₀_sub_S₂ : D.U₀ ⊆ D.U₀ * D.U₀ := fun y hy => ⟨1, D.one_mem_U₀, y, hy, one_mul y⟩
theorem S₃_sub_S₄ : D.U₀ * (D.U₀ * D.U₀) ⊆ D.U₀ * D.U₀ * (D.U₀ * D.U₀) :=
  Set.mul_subset_mul D.U₀_sub_S₂ subset_rfl
theorem S₂_sub_S₄ : D.U₀ * D.U₀ ⊆ D.U₀ * D.U₀ * (D.U₀ * D.U₀) :=
  D.S₂_sub_S₃.trans D.S₃_sub_S₄
theorem U₀_sub_Ub : D.U₀ ⊆ D.B.Ub := (D.U₀_sub_S₂.trans D.S₂_sub_S₄).trans D.S₄_sub
theorem ν_nonneg {ε : ℝ} (hε : 0 ≤ ε) (g : G) : 0 ≤ D.ν ε g :=
  add_nonneg (escNorm_nonneg _ _) hε
theorem ν_inv (ε : ℝ) (g : G) : D.ν ε g⁻¹ = D.ν ε g := by
  simp only [ν, escNorm_inv D.inv_U₀]
theorem escNorm_le_ν {ε : ℝ} (hε : 0 ≤ ε) (g : G) : escNorm D.U₀ g ≤ D.ν ε g :=
  le_add_of_nonneg_right hε
theorem L_pos' : (0 : ℝ) < D.L := by exact_mod_cast D.L_pos
theorem ν₁_nonneg (g : G) : 0 ≤ D.ν₁ g := by
  unfold ν₁; split_ifs
  · exact inv_nonneg.2 D.L_pos'.le
  · exact zero_le_one
theorem inv_L_le_ν₁ (g : G) : (D.L : ℝ)⁻¹ ≤ D.ν₁ g := by
  unfold ν₁; split_ifs
  · exact le_rfl
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast D.L_pos)
theorem ν₁_of_mem {g : G} (hg : g ∈ D.U₁) : D.ν₁ g = (D.L : ℝ)⁻¹ := by simp [ν₁, hg]
theorem ν₁_of_notMem {g : G} (hg : g ∉ D.U₁) : D.ν₁ g = 1 := by simp [ν₁, hg]
theorem ν₁_inv (g : G) : D.ν₁ g⁻¹ = D.ν₁ g := by
  have : g⁻¹ ∈ D.U₁ ↔ g ∈ D.U₁ := by
    rw [← Set.mem_inv, D.inv_U₁]
  by_cases hg : g ∈ D.U₁
  · rw [D.ν₁_of_mem hg, D.ν₁_of_mem (this.2 hg)]
  · rw [D.ν₁_of_notMem hg, D.ν₁_of_notMem (fun h => hg (this.1 h))]
theorem H13_mono {M M' ε : ℝ} (h : D.H13 M ε) (hMM : M ≤ M') (hε : 0 ≤ ε) : D.H13 M' ε :=
  fun l => (h l).trans (mul_le_mul_of_nonneg_right hMM (sum_map_nonneg (D.ν_nonneg hε) l))
theorem H13_init {ε : ℝ} (hε : 0 < ε) : D.H13 ε⁻¹ ε := by
  intro l
  cases l with
  | nil => simp [escNorm_one D.one_mem_U₀]
  | cons a l =>
    have h1 : ε ≤ ((a :: l).map (D.ν ε)).sum := by
      have := le_sum_map_of_mem (D.ν_nonneg hε.le) (List.mem_cons.2 (Or.inl rfl) : a ∈ a :: l)
      have h3 : ε ≤ D.ν ε a := le_add_of_nonneg_left (escNorm_nonneg _ _)
      linarith
    calc escNorm D.U₀ (a :: l).prod ≤ 1 := escNorm_le_one _ _
      _ = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ ≤ ε⁻¹ * ((a :: l).map (D.ν ε)).sum := by gcongr
theorem mem_S₂_of_ψ_ne_zero {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {x : G}
    (hx : D.ψ M ε x ≠ 0) : x ∈ D.U₀ * D.U₀ := by
  obtain ⟨l, hl, hs⟩ := exists_of_bump_ne_zero hM (D.ν_nonneg hε) D.one_mem_U₀ hx
  have hp := mem_of_escNorm_lt_one ((h13 l).trans_lt hs)
  have e : x = l.prod * (l.prod⁻¹ * x) := by group
  rw [e]
  exact Set.mul_mem_mul hp hl
theorem mem_S₂_of_η_ne_zero {x : G} (hx : D.η x ≠ 0) : x ∈ D.U₀ * D.U₀ := by
  obtain ⟨l, hl, hs⟩ := exists_of_bump_ne_zero one_pos D.ν₁_nonneg D.one_mem_U₀ hx
  rw [one_mul] at hs
  have hall : ∀ h ∈ l, h ∈ D.U₁ := by
    intro h hh
    by_contra hn
    have := le_sum_map_of_mem D.ν₁_nonneg hh
    rw [D.ν₁_of_notMem hn] at this
    linarith
  have hlen : l.length ≤ D.L := by
    have h1 := length_mul_le_sum_map D.inv_L_le_ν₁ l
    have h2 : (l.length : ℝ) * (D.L : ℝ)⁻¹ < 1 := h1.trans_lt hs
    rw [← div_eq_mul_inv, div_lt_one D.L_pos'] at h2
    exact_mod_cast h2.le
  have hp := D.prod_mem l hall hlen
  have e : x = l.prod * (l.prod⁻¹ * x) := by group
  rw [e]
  exact Set.mul_mem_mul hp hl
theorem ψ_eq_zero {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {x : G}
    (hx : x ∉ D.U₀ * D.U₀) : D.ψ M ε x = 0 := by
  by_contra h; exact hx (D.mem_S₂_of_ψ_ne_zero hM hε h13 h)
theorem η_eq_zero {x : G} (hx : x ∉ D.U₀ * D.U₀) : D.η x = 0 := by
  by_contra h; exact hx (D.mem_S₂_of_η_ne_zero h)
theorem ψ_nonneg (M ε : ℝ) (x : G) : 0 ≤ D.ψ M ε x := bump_nonneg x
theorem η_nonneg (x : G) : 0 ≤ D.η x := bump_nonneg x
theorem abs_ψ_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (x : G) : |D.ψ M ε x| ≤ 1 :=
  abs_bump_le hM (D.ν_nonneg hε) x
theorem abs_η_le (x : G) : |D.η x| ≤ 1 := abs_bump_le zero_le_one D.ν₁_nonneg x
theorem ψ_eq_one (M : ℝ) {ε : ℝ} (hε : 0 ≤ ε) {x : G} (hx : x ∈ D.U₀) : D.ψ M ε x = 1 :=
  bump_eq_one (D.ν_nonneg hε) hx
theorem η_eq_one {x : G} (hx : x ∈ D.U₀) : D.η x = 1 := bump_eq_one D.ν₁_nonneg hx
theorem abs_ldiff_ψ_le {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (g x : G) :
    |ldiff g (D.ψ M ε) x| ≤ M * D.ν ε g :=
  abs_ldiff_bump_le hM (D.ν_nonneg hε) (D.ν_inv ε) D.one_mem_U₀ g x
theorem abs_ldiff_η_le {k : G} (hk : k ∈ D.U₁) (x : G) : |ldiff k D.η x| ≤ (D.L : ℝ)⁻¹ := by
  have := abs_ldiff_bump_le zero_le_one D.ν₁_nonneg D.ν₁_inv D.one_mem_U₀ k x
  rwa [one_mul, D.ν₁_of_mem hk] at this
end Defs
section Conv
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure] (D : GleasonData G μ)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_ne_top {S : Set G} (hS : S ⊆ D.B.Ub) : μ S ≠ ∞ :=
  ((measure_mono (hS.trans subset_closure)).trans_lt
    D.B.isCompact_closure.measure_lt_top).ne
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem a₀_pos : 0 < D.a₀ :=
  ENNReal.toReal_pos (D.isOpen_U₀.measure_pos μ ⟨1, D.one_mem_U₀⟩).ne'
    (D.measure_ne_top D.U₀_sub_Ub)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_S₂_ne_top : μ (D.U₀ * D.U₀) ≠ ∞ := D.measure_ne_top (D.S₂_sub_S₄.trans D.S₄_sub)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_S₃_ne_top : μ (D.U₀ * (D.U₀ * D.U₀)) ≠ ∞ :=
  D.measure_ne_top (D.S₃_sub_S₄.trans D.S₄_sub)
omit [μ.IsHaarMeasure] in
theorem measurable_ψ {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) : Measurable (D.ψ M ε) :=
  measurable_bump hM (D.ν_nonneg hε) D.one_mem_U₀ D.isOpen_U₀
omit [μ.IsHaarMeasure] in
theorem measurable_η : Measurable D.η :=
  measurable_bump one_pos D.ν₁_nonneg D.one_mem_U₀ D.isOpen_U₀
theorem integrable_ψ {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) :
    Integrable (D.ψ M ε) μ :=
  integrable_of_bdd_of_notMem_eq_zero (D.measurable_ψ hM hε) (D.abs_ψ_le hM.le hε)
    D.measure_S₂_ne_top fun _ hy => D.ψ_eq_zero hM hε h13 hy
omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem φ_nonneg (M ε : ℝ) (x : G) : 0 ≤ D.φ M ε x :=
  conv_nonneg (D.ψ_nonneg M ε) D.η_nonneg x
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem abs_φ_le {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) (x : G) :
    |D.φ M ε x| ≤ D.B₀ := by
  have := abs_conv_le (μ := μ) (S := D.U₀ * D.U₀) D.measure_S₂_ne_top
    (fun y _ => D.abs_ψ_le hM.le hε y) (fun _ hy => D.ψ_eq_zero hM hε h13 hy) D.abs_η_le x
  rw [one_mul, one_mul] at this
  exact this
omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem mem_S₄_of_φ_ne_zero {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {x : G}
    (hx : D.φ M ε x ≠ 0) : x ∈ D.U₀ * D.U₀ * (D.U₀ * D.U₀) :=
  mem_mul_of_conv_ne_zero (fun _ hy => D.mem_S₂_of_ψ_ne_zero hM hε h13 hy)
    (fun _ hy => D.mem_S₂_of_η_ne_zero hy) hx
theorem a₀_le_φ_one {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) :
    D.a₀ ≤ D.φ M ε 1 := by
  have := le_conv (μ := μ) (U := D.U₀) (c := 1) D.isOpen_U₀.measurableSet
    (D.integrable_ψ hM hε h13) D.measurable_η D.abs_η_le (D.ψ_nonneg M ε) D.η_nonneg
    (x := 1) fun y hy => by
      have hy' : y⁻¹ ∈ D.U₀ := by rw [← Set.mem_inv, D.inv_U₀]; exact hy
      rw [D.ψ_eq_one M hε hy, mul_one, D.η_eq_one hy', mul_one]
  rw [one_mul] at this
  exact this
theorem escNorm_le_tnorm {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) (g : G) :
    escNorm D.U₀ g ≤ D.m₄ / D.a₀ * tnorm (D.φ M ε) g := by
  have hB := D.abs_φ_le hM hε h13
  have ha₀ := D.a₀_pos
  have hs := tnorm_nonneg (D.φ M ε) g
  have key : escNorm (D.U₀ * D.U₀ * (D.U₀ * D.U₀)) g ≤ tnorm (D.φ M ε) g / D.a₀ := by
    rw [escNorm_le_iff (div_nonneg hs ha₀.le)]
    intro i hi hic
    have his : (i : ℝ) * tnorm (D.φ M ε) g < D.a₀ := by
      rw [mul_div_assoc', div_lt_one ha₀] at hic; exact hic
    have h1 : |ldiff (g⁻¹ ^ i) (D.φ M ε) 1| ≤ tnorm (D.φ M ε) (g⁻¹ ^ i) :=
      abs_ldiff_le_tnorm hB _ 1
    have h2 : tnorm (D.φ M ε) (g⁻¹ ^ i) ≤ i * tnorm (D.φ M ε) g⁻¹ := tnorm_pow_le hB _ _
    rw [tnorm_inv hB] at h2
    have h3 : ldiff (g⁻¹ ^ i) (D.φ M ε) 1 = D.φ M ε 1 - D.φ M ε (g ^ i) := by
      simp [ldiff_apply, inv_pow]
    have h4 := D.a₀_le_φ_one hM hε h13
    refine D.mem_S₄_of_φ_ne_zero hM hε h13 fun h0 => ?_
    rw [h3, h0, sub_zero, abs_of_nonneg (D.φ_nonneg M ε 1)] at h1
    linarith
  calc escNorm D.U₀ g ≤ D.m₄ * escNorm (D.U₀ * D.U₀ * (D.U₀ * D.U₀)) g := D.escNorm_le_m₄ g
    _ ≤ D.m₄ * (tnorm (D.φ M ε) g / D.a₀) := by gcongr; exact D.m₄_nonneg
    _ = D.m₄ / D.a₀ * tnorm (D.φ M ε) g := by ring
theorem abs_ldiff_ldiff_φ_le {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) {g k : G}
    (hg : g ∈ D.U₀) (hk : k ∈ D.U₂) (x : G) :
    |ldiff k (ldiff g (D.φ M ε)) x| ≤ M * D.ν ε g * (D.L : ℝ)⁻¹ * D.b₃ := by
  have hψi := D.integrable_ψ hM hε h13
  rw [φ, ldiff_ldiff_conv hψi D.measurable_η D.abs_η_le g k x]
  refine abs_integral_le_mul_measure (S := D.U₀ * (D.U₀ * D.U₀)) D.measure_S₃_ne_top
    (fun y hy => ?_) (fun y hy => ?_)
  · rw [abs_mul]
    have := D.ν_nonneg hε g
    exact mul_le_mul (D.abs_ldiff_ψ_le hM.le hε g y) (D.abs_ldiff_η_le (D.conj_mem k hk y hy) _)
      (abs_nonneg _) (by positivity)
  · have h1 : D.ψ M ε y = 0 := D.ψ_eq_zero hM hε h13 fun h => hy (D.S₂_sub_S₃ h)
    have h2 : D.ψ M ε (g⁻¹ * y) = 0 := D.ψ_eq_zero hM hε h13 fun h =>
      hy ⟨g, hg, g⁻¹ * y, h, mul_inv_cancel_left g y⟩
    rw [ldiff_apply, h1, h2, sub_zero, zero_mul]
theorem tnorm_φ_le {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) (g : G) :
    tnorm (D.φ M ε) g ≤ (D.B₀ * D.c₂ + M * D.b₃ / D.L) * D.ν ε g := by
  have hB := D.abs_φ_le hM hε h13
  set c := M * D.ν ε g * (D.L : ℝ)⁻¹ * D.b₃ with hc
  have hc0 : 0 ≤ c := by
    have := D.ν_nonneg hε g; have := D.b₃_nonneg; have := D.L_pos'
    positivity
  have step : tnorm (D.φ M ε) g ≤ D.B₀ * escNorm D.U₂ g + c := by
    refine le_mul_escNorm_add D.B₀_nonneg fun n hn hpow => ?_
    have h := tnorm_pow_ge_of_le hB g n (c := c) fun i hi x => by
      obtain ⟨hi1, hin⟩ := Finset.mem_Ico.1 hi
      have hg1 : g ∈ D.U₂ := by simpa using hpow 1 le_rfl (lt_of_le_of_lt hi1 hin)
      exact D.abs_ldiff_ldiff_φ_le hM hε h13 (D.U₂_sub hg1) (hpow i hi1 hin) x
    have hgn : tnorm (D.φ M ε) (g ^ n) ≤ D.B₀ :=
      tnorm_le_of_nonneg_of_le (D.φ_nonneg M ε) (fun x => (le_abs_self _).trans (hB x)) _
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hcn := mul_le_mul_of_nonneg_right hcast hc0
    rw [div_add' _ _ _ hn0.ne', le_div_iff₀ hn0]
    linarith
  have h2 := D.escNorm_le_c₂ g
  have h3 := D.escNorm_le_ν hε g
  have hB₀ := D.B₀_nonneg
  have hc₂ := D.c₂_nonneg
  calc tnorm (D.φ M ε) g ≤ D.B₀ * escNorm D.U₂ g + c := step
    _ ≤ D.B₀ * (D.c₂ * D.ν ε g) + c := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hc₂)
    _ = (D.B₀ * D.c₂ + M * D.b₃ / D.L) * D.ν ε g := by rw [hc]; ring
theorem bootstrap {M ε : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (h13 : D.H13 M ε) :
    D.H13 (D.Bc + M / 2) ε := by
  intro l
  have hB := D.abs_φ_le hM hε h13
  have hK : 0 ≤ D.m₄ / D.a₀ := div_nonneg D.m₄_nonneg D.a₀_nonneg
  have hS := sum_map_nonneg (D.ν_nonneg hε) l
  have hcoef : D.m₄ / D.a₀ * (D.B₀ * D.c₂ + M * D.b₃ / D.L) ≤ D.Bc + M / 2 := by
    have e : D.m₄ / D.a₀ * (D.B₀ * D.c₂ + M * D.b₃ / D.L)
        = D.Bc + M * (D.m₄ / D.a₀ * D.b₃ / D.L) := by unfold Bc; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left D.L_large' hM.le
    linarith
  calc escNorm D.U₀ l.prod ≤ D.m₄ / D.a₀ * tnorm (D.φ M ε) l.prod :=
        D.escNorm_le_tnorm hM hε h13 _
    _ ≤ D.m₄ / D.a₀ * (l.map (tnorm (D.φ M ε))).sum := by
        gcongr; exact tnorm_list_prod_le hB l
    _ ≤ D.m₄ / D.a₀ * (l.map fun g => (D.B₀ * D.c₂ + M * D.b₃ / D.L) * D.ν ε g).sum := by
        gcongr; exact List.sum_le_sum fun g _ => D.tnorm_φ_le hM hε h13 g
    _ = D.m₄ / D.a₀ * (D.B₀ * D.c₂ + M * D.b₃ / D.L) * (l.map (D.ν ε)).sum := by
        rw [List.sum_map_mul_left]; ring
    _ ≤ (D.Bc + M / 2) * (l.map (D.ν ε)).sum := by gcongr
theorem H13_iter {ε : ℝ} (hε : 0 < ε) (k : ℕ) : D.H13 (2 * D.Bc + ε⁻¹ / 2 ^ k) ε := by
  induction k with
  | zero =>
    refine D.H13_mono (D.H13_init hε) ?_ hε.le
    simp only [pow_zero, div_one]
    linarith [D.Bc_nonneg]
  | succ k ih =>
    have hM : 0 < 2 * D.Bc + ε⁻¹ / 2 ^ k := by have := D.Bc_nonneg; positivity
    have h := D.bootstrap hM hε.le ih
    have e : D.Bc + (2 * D.Bc + ε⁻¹ / 2 ^ k) / 2 = 2 * D.Bc + ε⁻¹ / 2 ^ (k + 1) := by
      rw [pow_succ]; field_simp; ring
    rw [e] at h
    exact h
theorem H13_final {ε : ℝ} (hε : 0 < ε) : D.H13 (2 * D.Bc + 1) ε := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ε⁻¹ (one_lt_two : (1 : ℝ) < 2)
  refine D.H13_mono (D.H13_iter hε k) ?_ hε.le
  have : ε⁻¹ / 2 ^ k ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hk.le
  linarith
theorem escNorm_prod_le (l : List G) :
    escNorm D.U₀ l.prod ≤ (2 * D.Bc + 1) * (l.map (escNorm D.U₀)).sum := by
  set K := 2 * D.Bc + 1 with hK
  have hK1 : 1 ≤ K := by linarith [D.Bc_nonneg]
  have hS := sum_map_nonneg (escNorm_nonneg D.U₀) l
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hlen : (0 : ℝ) < l.length + 1 := by positivity
  set ε := δ / (K * (l.length + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have h := D.H13_final hε0 l
  have e : (l.map (D.ν ε)).sum = (l.map (escNorm D.U₀)).sum + l.length * ε :=
    sum_map_add_const (escNorm D.U₀) ε l
  rw [e] at h
  have h2 : K * (l.length * ε) ≤ δ := by
    rw [hε]
    have hKpos : 0 < K := by linarith
    rw [show K * (l.length * (δ / (K * (l.length + 1)))) = δ * (l.length / (l.length + 1)) by
      field_simp]
    have : (l.length : ℝ) / (l.length + 1) ≤ 1 := by
      rw [div_le_one hlen]; linarith
    nlinarith
  nlinarith
end Conv
end GleasonData
section Main
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem NSSBase.exists_gleasonData [MeasurableSpace G] [BorelSpace G] (B : NSSBase G)
    (μ : Measure G) [μ.IsHaarMeasure] : ∃ D : GleasonData G μ, D.B = B := by
  obtain ⟨V₁, hV₁o, hV₁1, hV₁⟩ := exists_open_nhds_one_mul_subset B.mem_nhds
  obtain ⟨V₂, hV₂o, hV₂1, hV₂⟩ := exists_open_nhds_one_mul_subset (hV₁o.mem_nhds hV₁1)
  set U₀ : Set G := V₂ ∩ V₂⁻¹ with hU₀
  have hU₀o : IsOpen U₀ := hV₂o.inter hV₂o.inv
  have h1 : (1 : G) ∈ U₀ := ⟨hV₂1, by simpa using hV₂1⟩
  have hinv : U₀⁻¹ = U₀ := by rw [hU₀, Set.inter_inv, inv_inv, Set.inter_comm]
  have hU₀V₂ : U₀ ⊆ V₂ := Set.inter_subset_left
  have hS₂ : U₀ * U₀ ⊆ V₁ := (Set.mul_subset_mul hU₀V₂ hU₀V₂).trans hV₂
  have hS₄ : U₀ * U₀ * (U₀ * U₀) ⊆ B.Ub := (Set.mul_subset_mul hS₂ hS₂).trans hV₁
  have hU₀S₂ : U₀ ⊆ U₀ * U₀ := fun y hy => ⟨1, h1, y, hy, one_mul y⟩
  have h1S₂ : (1 : G) ∈ U₀ * U₀ := ⟨1, h1, 1, h1, one_mul 1⟩
  have hS₂S₄ : U₀ * U₀ ⊆ U₀ * U₀ * (U₀ * U₀) := fun y hy => ⟨1, h1S₂, y, hy, one_mul y⟩
  have hU₀Ub : U₀ ⊆ B.Ub := (hU₀S₂.trans hS₂S₄).trans hS₄
  have hU₀n : U₀ ∈ 𝓝 (1 : G) := hU₀o.mem_nhds h1
  obtain ⟨m₄, hm₄1, hm₄⟩ := B.escNorm_le hS₄ hU₀n
  set a₀ := (μ U₀).toReal with ha₀
  set b₃ := (μ (U₀ * (U₀ * U₀))).toReal with hb₃
  have hb₃0 : 0 ≤ b₃ := ENNReal.toReal_nonneg
  have ha₀0 : 0 ≤ a₀ := ENNReal.toReal_nonneg
  set L : ℕ := ⌈2 * (m₄ / a₀ * b₃)⌉₊ + 1 with hL
  have hLpos : 0 < L := Nat.succ_pos _
  have hLlarge : m₄ / a₀ * b₃ / L ≤ 1 / 2 := by
    have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
    have : 2 * (m₄ / a₀ * b₃) ≤ L := (Nat.le_ceil _).trans (by rw [hL]; push_cast; linarith)
    rw [div_le_iff₀ hL0]
    linarith
  obtain ⟨W, hW, hWprod⟩ := exists_nhds_list_prod_mem L hU₀n
  set U₁ : Set G := W ∩ W⁻¹ with hU₁
  have hU₁n : U₁ ∈ 𝓝 (1 : G) := inter_mem hW (inv_mem_nhds_one G hW)
  have hU₁inv : U₁⁻¹ = U₁ := by rw [hU₁, Set.inter_inv, inv_inv, Set.inter_comm]
  have hev : ∀ᶠ k in 𝓝 (1 : G), ∀ y ∈ closure B.Ub, y⁻¹ * k * y ∈ U₁ := by
    refine B.isCompact_closure.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : Continuous fun z : G × G => z.2⁻¹ * z.1 * z.2 := by fun_prop
    have ht : Tendsto (fun z : G × G => z.2⁻¹ * z.1 * z.2) (𝓝 (1, y)) (𝓝 1) := by
      simpa using hc.tendsto (1, y)
    exact ht hU₁n
  set U₂ : Set G := {k | ∀ y ∈ closure B.Ub, y⁻¹ * k * y ∈ U₁} ∩ U₀ with hU₂
  have hU₂n : U₂ ∈ 𝓝 (1 : G) := inter_mem hev hU₀n
  obtain ⟨c₂, hc₂1, hc₂⟩ := B.escNorm_le hU₀Ub hU₂n
  have hS₃Ub : U₀ * (U₀ * U₀) ⊆ B.Ub :=
    (Set.mul_subset_mul hU₀S₂ subset_rfl).trans hS₄
  exact ⟨{
    B := B
    U₀ := U₀
    U₁ := U₁
    U₂ := U₂
    L := L
    m₄ := m₄
    c₂ := c₂
    isOpen_U₀ := hU₀o
    one_mem_U₀ := h1
    inv_U₀ := hinv
    S₄_sub := hS₄
    L_pos := hLpos
    inv_U₁ := hU₁inv
    prod_mem := fun l hl hlen => hWprod l (fun h hh => (hl h hh).1) hlen
    U₂_sub := Set.inter_subset_right
    conj_mem := fun k hk y hy => hk.1 y (subset_closure (hS₃Ub hy))
    m₄_nonneg := by linarith
    escNorm_le_m₄ := hm₄
    c₂_nonneg := by linarith
    escNorm_le_c₂ := hc₂
    L_large := hLlarge }, rfl⟩
theorem NSSBase.exists_escNorm_prod_le [LocallyCompactSpace G] (B : NSSBase G) :
    ∃ U₀ : Set G, IsOpen U₀ ∧ (1 : G) ∈ U₀ ∧ U₀⁻¹ = U₀ ∧ U₀ ^ 4 ⊆ B.Ub ∧
      ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ l : List G, escNorm U₀ l.prod ≤ K₀ * (l.map (escNorm U₀)).sum := by
  borelize G
  obtain ⟨D, rfl⟩ := B.exists_gleasonData (Measure.haar : Measure G)
  refine ⟨D.U₀, D.isOpen_U₀, D.one_mem_U₀, D.inv_U₀, ?_, 2 * D.Bc + 1,
    by linarith [D.Bc_nonneg], D.escNorm_prod_le⟩
  have : D.U₀ ^ 4 = D.U₀ * D.U₀ * (D.U₀ * D.U₀) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [this]
  exact D.S₄_sub
end Main
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
open scoped Pointwise
namespace GleasonAux
section ProdInf
variable {G : Type*} [Group G]
def prodInf (ν : G → ℝ) (g : G) : ℝ := ⨅ l : {l : List G // l.prod = g}, (l.1.map ν).sum
variable {ν : G → ℝ}
instance nonempty_factorisation (g : G) : Nonempty {l : List G // l.prod = g} :=
  ⟨⟨[g], by simp⟩⟩
theorem bddBelow_prodInf (hν : ∀ g, 0 ≤ ν g) (g : G) :
    BddBelow (Set.range fun l : {l : List G // l.prod = g} => (l.1.map ν).sum) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact sum_map_nonneg hν l.1⟩
theorem prodInf_nonneg (hν : ∀ g, 0 ≤ ν g) (g : G) : 0 ≤ prodInf ν g :=
  Real.iInf_nonneg fun l => sum_map_nonneg hν l.1
theorem prodInf_le (hν : ∀ g, 0 ≤ ν g) {g : G} (l : List G) (hl : l.prod = g) :
    prodInf ν g ≤ (l.map ν).sum :=
  ciInf_le (bddBelow_prodInf hν g) ⟨l, hl⟩
theorem prodInf_le_self (hν : ∀ g, 0 ≤ ν g) (g : G) : prodInf ν g ≤ ν g := by
  simpa using prodInf_le hν [g] (by simp)
theorem prodInf_one (hν : ∀ g, 0 ≤ ν g) : prodInf ν (1 : G) = 0 :=
  le_antisymm (by simpa using prodInf_le hν (g := (1 : G)) [] rfl) (prodInf_nonneg hν 1)
theorem prodInf_mul_le (hν : ∀ g, 0 ≤ ν g) (g h : G) :
    prodInf ν (g * h) ≤ prodInf ν g + prodInf ν h := by
  have key : ∀ (l₁ : {l : List G // l.prod = g}) (l₂ : {l : List G // l.prod = h}),
      prodInf ν (g * h) ≤ (l₁.1.map ν).sum + (l₂.1.map ν).sum := by
    intro l₁ l₂
    have := prodInf_le hν (l₁.1 ++ l₂.1) (by rw [List.prod_append, l₁.2, l₂.2])
    simpa [List.map_append, List.sum_append] using this
  have h1 : ∀ l₁ : {l : List G // l.prod = g},
      prodInf ν (g * h) - (l₁.1.map ν).sum ≤ prodInf ν h :=
    fun l₁ => le_ciInf fun l₂ => by linarith [key l₁ l₂]
  have h2 : prodInf ν (g * h) - prodInf ν h ≤ prodInf ν g :=
    le_ciInf fun l₁ => by linarith [h1 l₁]
  linarith
theorem prodInf_inv_le (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g) (g : G) :
    prodInf ν g⁻¹ ≤ prodInf ν g := by
  refine le_ciInf fun l => ?_
  have hl : ((l.1.map fun x => x⁻¹).reverse).prod = g⁻¹ := by
    rw [← List.prod_inv_reverse, l.2]
  refine (prodInf_le hν _ hl).trans (le_of_eq ?_)
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  congr 2
  funext x
  simp [hsymm]
theorem prodInf_inv (hν : ∀ g, 0 ≤ ν g) (hsymm : ∀ g, ν g⁻¹ = ν g) (g : G) :
    prodInf ν g⁻¹ = prodInf ν g :=
  le_antisymm (prodInf_inv_le hν hsymm g) (by simpa using prodInf_inv_le hν hsymm g⁻¹)
theorem prodInf_pow_le (hν : ∀ g, 0 ≤ ν g) (g : G) (n : ℕ) :
    prodInf ν (g ^ n) ≤ n * prodInf ν g := by
  induction n with
  | zero => simp [prodInf_one hν]
  | succ n ih =>
    rw [pow_succ]
    calc prodInf ν (g ^ n * g) ≤ prodInf ν (g ^ n) + prodInf ν g := prodInf_mul_le hν _ _
      _ ≤ n * prodInf ν g + prodInf ν g := by linarith
      _ = ((n + 1 : ℕ) : ℝ) * prodInf ν g := by push_cast; ring
theorem le_mul_prodInf {K : ℝ} (hK : 0 < K)
    (h : ∀ l : List G, ν l.prod ≤ K * (l.map ν).sum) (g : G) : ν g ≤ K * prodInf ν g := by
  have : ν g / K ≤ prodInf ν g := le_ciInf fun l => by
    rw [div_le_iff₀ hK]
    have := h l.1
    rw [l.2] at this
    linarith
  rwa [div_le_iff₀ hK, mul_comm] at this
end ProdInf
end GleasonAux
open GleasonAux
section Main
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem NSSBase.nonempty_weakGleasonNorm_of_prod_le (B : NSSBase G) {U₀ : Set G}
    (hU₀o : IsOpen U₀) (h1 : (1 : G) ∈ U₀) (hinv : U₀⁻¹ = U₀) (hU₀B : U₀ ⊆ B.Ub) {K₀ : ℝ}
    (hK₀ : 1 ≤ K₀) (hK : ∀ l : List G, escNorm U₀ l.prod ≤ K₀ * (l.map (escNorm U₀)).sum) :
    Nonempty (WeakGleasonNorm G) := by
  set N : G → ℝ := prodInf (escNorm U₀) with hNdef
  have hν : ∀ g, 0 ≤ escNorm U₀ g := escNorm_nonneg U₀
  have hsymm : ∀ g, escNorm U₀ g⁻¹ = escNorm U₀ g := escNorm_inv hinv
  have hK₀pos : 0 < K₀ := by linarith
  have hN0 : ∀ g, 0 ≤ N g := prodInf_nonneg hν
  have hNle : ∀ g, N g ≤ escNorm U₀ g := prodInf_le_self hν
  have hleN : ∀ g, escNorm U₀ g ≤ K₀ * N g := le_mul_prodInf hK₀pos hK
  have hN1 : N 1 = 0 := prodInf_one hν
  have hNinv : ∀ g, N g⁻¹ = N g := prodInf_inv hν hsymm
  have hNmul : ∀ g h, N (g * h) ≤ N g + N h := prodInf_mul_le hν
  have hU₀n : U₀ ∈ 𝓝 (1 : G) := hU₀o.mem_nhds h1
  have hsmall : ∀ U ∈ 𝓝 (1 : G), ∃ r > 0, {g | N g < r} ⊆ U := by
    intro U hU
    obtain ⟨m, hm⟩ := B.exists_pow_mem hU₀B hU
    refine ⟨(K₀ * (m + 1))⁻¹, by positivity, fun g hg => hm g fun i hi him => ?_⟩
    apply pow_mem_of_mul_escNorm_lt hi
    have hg' : N g < (K₀ * (m + 1))⁻¹ := hg
    have h3 : escNorm U₀ g < ((m : ℝ) + 1)⁻¹ := by
      calc escNorm U₀ g ≤ K₀ * N g := hleN g
        _ < K₀ * (K₀ * (m + 1))⁻¹ := by gcongr
        _ = ((m : ℝ) + 1)⁻¹ := by field_simp
    have h4 : (i : ℝ) ≤ m := by exact_mod_cast him
    have h5 := hν g
    calc (i : ℝ) * escNorm U₀ g ≤ m * escNorm U₀ g := by gcongr
      _ ≤ m * ((m : ℝ) + 1)⁻¹ := by gcongr
      _ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]
        linarith
  have hnhds : ∀ r > 0, {g | N g < r} ∈ 𝓝 (1 : G) := by
    intro r hr
    filter_upwards [setOf_escNorm_le_mem_nhds hU₀n (half_pos hr)] with g hg
    exact (hNle g).trans_lt (lt_of_le_of_lt hg (half_lt_self hr))
  obtain ⟨V, hVo, hV1, hVV⟩ := exists_open_nhds_one_mul_subset hU₀n
  set U₁ : Set G := V ∩ V⁻¹ with hU₁
  have hU₁n : U₁ ∈ 𝓝 (1 : G) :=
    inter_mem (hVo.mem_nhds hV1) (inv_mem_nhds_one G (hVo.mem_nhds hV1))
  have hU₁inv : U₁⁻¹ = U₁ := by rw [hU₁, Set.inter_inv, inv_inv, Set.inter_comm]
  have hU₁U₀ : U₁ * U₁ ⊆ U₀ :=
    (Set.mul_subset_mul Set.inter_subset_left Set.inter_subset_left).trans hVV
  have h1U₁ : (1 : G) ∈ U₁ := mem_of_mem_nhds hU₁n
  have hU₁sub : U₁ ⊆ U₀ := fun x hx => hU₁U₀ ⟨x, hx, 1, h1U₁, mul_one x⟩
  obtain ⟨c₁, hc₁, hc₁le⟩ := B.escNorm_le hU₀B hU₁n
  obtain ⟨r₁, hr₁, hr₁sub⟩ := hsmall U₁ hU₁n
  set C : ℝ := max 2 (max (2 * K₀ * c₁) (2 / r₁)) with hC
  have hC2 : 2 ≤ C := le_max_left _ _
  have hC0 : 0 < C := by linarith
  have hCK : 2 * K₀ * c₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCr : 2 / r₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hCinv : C⁻¹ < r₁ := by
    rw [inv_lt_comm₀ hC0 hr₁]
    calc r₁⁻¹ < 2 / r₁ := by
          rw [div_eq_mul_inv]; linarith [inv_pos.2 hr₁]
      _ ≤ C := hCr
  have hescape : ∀ (g : G) (n : ℕ), (n : ℝ) * N g ≤ C⁻¹ → (n : ℝ) * N g ≤ C * N (g ^ n) := by
    intro g n hgn
    rcases eq_or_ne g 1 with rfl | hg
    · rw [hN1, mul_zero]; exact mul_nonneg hC0.le (hN0 _)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, zero_mul]; exact mul_nonneg hC0.le (hN0 _)
    have hpow : ∀ i : ℕ, 1 ≤ i → i ≤ n → g ^ i ∈ U₁ := by
      intro i _ hin
      refine hr₁sub ?_
      show N (g ^ i) < r₁
      have hi' : (i : ℝ) ≤ n := by exact_mod_cast hin
      calc N (g ^ i) ≤ i * N g := prodInf_pow_le hν g i
        _ ≤ n * N g := by gcongr; exact hN0 g
        _ ≤ C⁻¹ := hgn
        _ < r₁ := hCinv
    rcases escNorm_cases U₀ g with ⟨he, -⟩ | ⟨m, hm, hgm, -, he⟩
    · exact absurd (B.eq_one_of_escNorm_eq_zero hU₀B he) hg
    have hnm : n < m := by
      by_contra hmn
      push Not at hmn
      exact hgm (hU₁sub (hpow m hm hmn))
    set q := m / n + 1 with hq
    have hqn_gt : m < q * n := by rw [hq, add_mul, one_mul]; exact Nat.lt_div_mul_add hn
    have hqn_le : q * n ≤ m + n := by
      rw [hq, add_mul, one_mul]; have := Nat.div_mul_le_self m n; omega
    have hq1 : 1 ≤ q := Nat.le_add_left 1 _
    have hnot : (g ^ n) ^ q ∉ U₁ := by
      intro hmem
      have hi1 : 1 ≤ q * n - m := by omega
      have hin : q * n - m ≤ n := by omega
      have e : g ^ m = g ^ (n * q) * (g ^ (q * n - m))⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq, ← pow_add]
        congr 1
        rw [mul_comm n q]
        omega
      have hi : g ^ (q * n - m) ∈ U₁⁻¹ := by rw [hU₁inv]; exact hpow _ hi1 hin
      apply hgm
      rw [e]
      refine hU₁U₀ (Set.mul_mem_mul ?_ (Set.mem_inv.1 hi))
      rwa [pow_mul]
    have hesc : (q : ℝ)⁻¹ ≤ escNorm U₁ (g ^ n) := inv_le_escNorm_of_pow_notMem hq1 hnot
    have hqm : (q : ℝ) * n ≤ 2 * m := by exact_mod_cast (by omega : q * n ≤ 2 * m)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
    calc (n : ℝ) * N g ≤ n * escNorm U₀ g := by gcongr; exact hNle g
      _ = n / m := by rw [he, div_eq_mul_inv]
      _ ≤ 2 / q := by rw [div_le_div_iff₀ hm0 hq0]; linarith
      _ ≤ 2 * escNorm U₁ (g ^ n) := by rw [div_eq_mul_inv]; gcongr
      _ ≤ 2 * (c₁ * escNorm U₀ (g ^ n)) := by gcongr; exact hc₁le _
      _ ≤ 2 * (c₁ * (K₀ * N (g ^ n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hleN _) (by linarith))
            (by norm_num)
      _ = 2 * K₀ * c₁ * N (g ^ n) := by ring
      _ ≤ C * N (g ^ n) := by gcongr; exact hN0 _
  exact ⟨{
    N := N
    C := C
    two_le_C := hC2
    map_one := hN1
    map_inv := hNinv
    mul_le := hNmul
    eq_one := fun g hg => B.eq_one_of_escNorm_eq_zero hU₀B
      (le_antisymm (by simpa [hg] using hleN g) (hν g))
    continuous := WeakGleasonNorm.continuous_of_mul_le hNinv hNmul hnhds
    small_subset := hsmall
    escape := hescape }⟩
theorem nonempty_weakGleasonNorm {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (h : NoSmallSubgroups G) :
    Nonempty (WeakGleasonNorm G) := by
  obtain ⟨B⟩ := exists_nssBase h
  obtain ⟨U₀, hU₀o, h1, hinv, hU₀4, K₀, hK₀, hK⟩ := B.exists_escNorm_prod_le
  have hU₀B : U₀ ⊆ B.Ub := by
    refine subset_trans ?_ hU₀4
    have h3 : (1 : G) ∈ U₀ ^ 3 := by simpa using Set.pow_mem_pow (n := 3) h1
    intro x hx
    rw [pow_succ]
    exact ⟨1, h3, x, hx, one_mul x⟩
  exact B.nonempty_weakGleasonNorm_of_prod_le hU₀o h1 hinv hU₀B hK₀ hK
end Main
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open MeasureTheory Filter Topology Set
open scoped Pointwise ENNReal
namespace WeakGleasonNorm
variable {G : Type*} [Group G] [TopologicalSpace G] (𝒩 : WeakGleasonNorm G)
theorem N_le_of_pow_le_mul {x : G} {δ a : ℝ} (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹) (hδ0 : 0 ≤ δ)
    (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2)
    (hx : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * a ≤ 1 → 𝒩.N (x ^ m) ≤ δ) :
    𝒩.N x ≤ 2 * 𝒩.C * δ * a := by
  rcases ha.eq_or_lt with rfl | hapos
  · have : x = 1 := 𝒩.eq_one_of_forall_pow_le hδ fun m => by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simpa using hδ0
      · exact hx m hm (by simp)
    simp [this]
  · set n := ⌊a⁻¹⌋₊ with hn
    have hinv2 : 2 ≤ a⁻¹ := by
      rw [le_inv_comm₀ two_pos hapos]; linarith
    have hn1 : 1 ≤ n := by rw [hn, Nat.one_le_floor_iff]; linarith
    have hnle : (n : ℝ) ≤ a⁻¹ := Nat.floor_le (by positivity)
    have hnlt : a⁻¹ < n + 1 := Nat.lt_floor_add_one _
    have h := 𝒩.N_le_of_pow_le hδ hn1 fun m hm hmn => hx m hm (by
      have hm' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      calc (m : ℝ) * a ≤ n * a := by gcongr
        _ ≤ a⁻¹ * a := by gcongr
        _ = 1 := inv_mul_cancel₀ hapos.ne')
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have h1 : 1 < a * (n + 1) := (inv_lt_iff_one_lt_mul₀' hapos).1 hnlt
    have h2 : 1 ≤ 2 * a * n := by nlinarith
    have hCδ : 0 ≤ 𝒩.C * δ := mul_nonneg 𝒩.C_pos.le hδ0
    calc 𝒩.N x ≤ 𝒩.C * δ / n := h
      _ ≤ 2 * 𝒩.C * δ * a := by
        rw [div_le_iff₀ hn0]
        nlinarith [mul_le_mul_of_nonneg_left h2 hCδ]
theorem N_conj_le_of_le {ε : ℝ} (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹) {y k : G}
    (hy : 𝒩.N y ≤ 2 * ε) (hk : 𝒩.N k ≤ ε / 2) : 𝒩.N (y⁻¹ * k * y) ≤ 10 * 𝒩.C * 𝒩.N k := by
  have h := 𝒩.N_le_of_pow_le_mul (x := y⁻¹ * k * y) (a := 𝒩.N k / ε) hε5 (by linarith)
    (div_nonneg (𝒩.nonneg k) hε.le) (by rw [div_le_iff₀ hε]; linarith) fun m _ hma => by
      have hmk : (m : ℝ) * 𝒩.N k ≤ ε := by
        rwa [mul_div_assoc', div_le_one hε] at hma
      have e : (y⁻¹ * k * y) ^ m = y⁻¹ * k ^ m * y := by
        simpa using conj_pow (i := m) (a := y⁻¹) (b := k)
      rw [e]
      have h1 := 𝒩.mul_le (y⁻¹ * k ^ m) y
      have h2 := 𝒩.mul_le y⁻¹ (k ^ m)
      have h3 := 𝒩.N_pow_le k m
      rw [𝒩.N_inv] at h2
      linarith
  calc 𝒩.N (y⁻¹ * k * y) ≤ 2 * 𝒩.C * (5 * ε) * (𝒩.N k / ε) := h
    _ = 10 * 𝒩.C * 𝒩.N k := by field_simp; ring
def bumpN (ε : ℝ) (x : G) : ℝ := max (1 - 𝒩.N x / ε) 0
variable {ε : ℝ}
theorem bumpN_nonneg (x : G) : 0 ≤ 𝒩.bumpN ε x := le_max_right _ _
theorem abs_bumpN_le (hε : 0 < ε) (x : G) : |𝒩.bumpN ε x| ≤ 1 := by
  rw [abs_of_nonneg (𝒩.bumpN_nonneg x)]
  refine max_le ?_ zero_le_one
  have := div_nonneg (𝒩.nonneg x) hε.le
  linarith
theorem bumpN_eq_zero (hε : 0 < ε) {x : G} (hx : ε ≤ 𝒩.N x) : 𝒩.bumpN ε x = 0 := by
  refine max_eq_right ?_
  have : 1 ≤ 𝒩.N x / ε := by rw [le_div_iff₀ hε]; linarith
  linarith
theorem N_lt_of_bumpN_ne_zero (hε : 0 < ε) {x : G} (hx : 𝒩.bumpN ε x ≠ 0) : 𝒩.N x < ε := by
  by_contra h
  exact hx (𝒩.bumpN_eq_zero hε (not_lt.1 h))
theorem half_le_bumpN (hε : 0 < ε) {x : G} (hx : 𝒩.N x ≤ ε / 2) : 1 / 2 ≤ 𝒩.bumpN ε x := by
  refine le_max_of_le_left ?_
  have : 𝒩.N x / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε]; linarith
  linarith
theorem abs_N_sub_N_inv_mul_le (g x : G) : |𝒩.N x - 𝒩.N (g⁻¹ * x)| ≤ 𝒩.N g := by
  have h1 := 𝒩.mul_le g (g⁻¹ * x)
  have h2 := 𝒩.mul_le g⁻¹ x
  rw [mul_inv_cancel_left] at h1
  rw [𝒩.N_inv] at h2
  rw [abs_le]; constructor <;> linarith
theorem abs_ldiff_bumpN_le (hε : 0 < ε) (g x : G) :
    |ldiff g (𝒩.bumpN ε) x| ≤ 𝒩.N g / ε := by
  rw [ldiff_apply, bumpN, bumpN]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have e : 1 - 𝒩.N x / ε - (1 - 𝒩.N (g⁻¹ * x) / ε) = -((𝒩.N x - 𝒩.N (g⁻¹ * x)) / ε) := by
    ring
  rw [e, abs_neg, abs_div, abs_of_pos hε]
  exact div_le_div_of_nonneg_right (𝒩.abs_N_sub_N_inv_mul_le g x) hε.le
theorem continuous_bumpN (ε : ℝ) : Continuous (𝒩.bumpN ε) :=
  ((continuous_const.sub (𝒩.continuous.div_const ε)).max continuous_const)
section Haar
variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [μ.IsHaarMeasure]
omit [IsTopologicalGroup G] in
theorem measurable_bumpN (ε : ℝ) : Measurable (𝒩.bumpN ε) :=
  (𝒩.continuous_bumpN ε).measurable
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem measure_lt_ne_top (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    μ {g | 𝒩.N g < ε} ≠ ∞ :=
  ((measure_mono fun g (hg : 𝒩.N g < ε) => (show 𝒩.N g ≤ 2 * ε by linarith)).trans_lt
    hK.measure_lt_top).ne
omit [IsTopologicalGroup G] in
theorem integrable_bumpN (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    Integrable (𝒩.bumpN ε) μ :=
  integrable_of_bdd_of_notMem_eq_zero (𝒩.measurable_bumpN ε) (𝒩.abs_bumpN_le hε)
    (𝒩.measure_lt_ne_top μ hε hK) fun _ hy => 𝒩.bumpN_eq_zero hε (not_lt.1 hy)
omit [IsTopologicalGroup G] [BorelSpace G] in
theorem abs_conv_bumpN_le (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) (x : G) :
    |conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) x| ≤ (μ {g | 𝒩.N g < ε}).toReal := by
  have := abs_conv_le (μ := μ) (S := {g | 𝒩.N g < ε}) (𝒩.measure_lt_ne_top μ hε hK)
    (fun y _ => 𝒩.abs_bumpN_le hε y) (fun _ hy => 𝒩.bumpN_eq_zero hε (not_lt.1 hy))
    (𝒩.abs_bumpN_le hε) x
  rwa [one_mul, one_mul] at this
omit [IsTopologicalGroup G] [BorelSpace G] [μ.IsHaarMeasure] in
theorem N_lt_of_conv_bumpN_ne_zero (hε : 0 < ε) {x : G}
    (hx : conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) x ≠ 0) : 𝒩.N x < 2 * ε := by
  have hsupp : Function.support (𝒩.bumpN ε) ⊆ {g | 𝒩.N g < ε} :=
    fun y hy => 𝒩.N_lt_of_bumpN_ne_zero hε hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul_of_conv_ne_zero hsupp hsupp hx
  have ha' : 𝒩.N a < ε := ha
  have hb' : 𝒩.N b < ε := hb
  linarith [𝒩.mul_le a b]
theorem conv_bumpN_one_pos (hε : 0 < ε) (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    0 < conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) 1 := by
  set U : Set G := {g | 𝒩.N g < ε / 2}
  have hUo : IsOpen U := 𝒩.isOpen_setOf_lt _
  have hU1 : (1 : G) ∈ U := by
    show 𝒩.N 1 < ε / 2
    rw [𝒩.N_one]; linarith
  have hUfin : μ U ≠ ∞ :=
    ((measure_mono fun g (hg : 𝒩.N g < ε / 2) => (show 𝒩.N g ≤ 2 * ε by linarith)).trans_lt
      hK.measure_lt_top).ne
  have hUpos : 0 < (μ U).toReal := ENNReal.toReal_pos (hUo.measure_pos μ ⟨1, hU1⟩).ne' hUfin
  have h := le_conv (μ := μ) (U := U) (c := 1 / 4) hUo.measurableSet (𝒩.integrable_bumpN μ hε hK)
    (𝒩.measurable_bumpN ε) (𝒩.abs_bumpN_le hε) 𝒩.bumpN_nonneg 𝒩.bumpN_nonneg (x := 1)
    fun y hy => by
      have hy' : 𝒩.N y ≤ ε / 2 := (show 𝒩.N y < ε / 2 from hy).le
      have h1 := 𝒩.half_le_bumpN hε hy'
      have h2 := 𝒩.half_le_bumpN hε (x := y⁻¹ * 1) (by rw [mul_one, 𝒩.N_inv]; exact hy')
      nlinarith
  have : 0 < 1 / 4 * (μ U).toReal := by positivity
  linarith
theorem abs_ldiff_ldiff_conv_le (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) {g k : G} (hg : 𝒩.N g ≤ ε) (hk : 𝒩.N k ≤ ε / 2)
    (x : G) :
    |ldiff k (ldiff g (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε))) x|
      ≤ 10 * 𝒩.C * (μ {g | 𝒩.N g ≤ 2 * ε}).toReal / ε ^ 2 * 𝒩.N g * 𝒩.N k := by
  rw [ldiff_ldiff_conv (𝒩.integrable_bumpN μ hε hK) (𝒩.measurable_bumpN ε)
    (𝒩.abs_bumpN_le hε) g k x]
  have hC := 𝒩.C_pos
  have hNg := 𝒩.nonneg g
  have hNk := 𝒩.nonneg k
  refine (abs_integral_le_mul_measure (S := {y | 𝒩.N y ≤ 2 * ε}) hK.measure_lt_top.ne
    (c := 𝒩.N g / ε * (10 * 𝒩.C * 𝒩.N k / ε)) (fun y hy => ?_) (fun y hy => ?_)).trans
    (le_of_eq ?_)
  · rw [abs_mul]
    have hy' : 𝒩.N y ≤ 2 * ε := hy
    have h1 := 𝒩.abs_ldiff_bumpN_le hε g y
    have h2 := 𝒩.abs_ldiff_bumpN_le hε (y⁻¹ * k * y) (y⁻¹ * x)
    have h3 := 𝒩.N_conj_le_of_le hε hε5 hy' hk
    refine mul_le_mul h1 (h2.trans ?_) (abs_nonneg _) (by positivity)
    exact div_le_div_of_nonneg_right h3 hε.le
  · have hy' : 2 * ε < 𝒩.N y := lt_of_not_ge hy
    have h1 : 𝒩.bumpN ε y = 0 := 𝒩.bumpN_eq_zero hε (by linarith)
    have h2 : 𝒩.bumpN ε (g⁻¹ * y) = 0 := 𝒩.bumpN_eq_zero hε (by
      have := 𝒩.mul_le g (g⁻¹ * y)
      rw [mul_inv_cancel_left] at this
      linarith)
    rw [ldiff_apply, h1, h2, sub_zero, zero_mul]
  · field_simp
theorem tnorm_conv_commutator_le (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) {g h : G} (hg : 𝒩.N g ≤ ε / 2) (hh : 𝒩.N h ≤ ε / 2) :
    tnorm (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε)) (g⁻¹ * h⁻¹ * g * h)
      ≤ 2 * (10 * 𝒩.C * (μ {g | 𝒩.N g ≤ 2 * ε}).toReal / ε ^ 2) * 𝒩.N g * 𝒩.N h := by
  have hB := 𝒩.abs_conv_bumpN_le μ hε hK
  have hg' : 𝒩.N g ≤ ε := by linarith
  have hh' : 𝒩.N h ≤ ε := by linarith
  have a := tnorm_le fun x => 𝒩.abs_ldiff_ldiff_conv_le μ hε hε5 hK hg' hh x
  have b := tnorm_le fun x => 𝒩.abs_ldiff_ldiff_conv_le μ hε hε5 hK hh' hg x
  refine (tnorm_commutator_le hB g h).trans ?_
  linarith
theorem N_le_tnorm (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) {x : G}
    (hx : tnorm (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε)) x
      ≤ conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) 1 / 4) :
    𝒩.N x ≤ 8 * 𝒩.C * ε / conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) 1
      * tnorm (conv μ (𝒩.bumpN ε) (𝒩.bumpN ε)) x := by
  have hB := 𝒩.abs_conv_bumpN_le μ hε hK
  have hp0 := 𝒩.conv_bumpN_one_pos μ hε hK
  have hsupp := fun y => 𝒩.N_lt_of_conv_bumpN_ne_zero μ hε (x := y)
  generalize conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) = φ at hB hp0 hsupp hx ⊢
  have hs0 : 0 ≤ tnorm φ x := tnorm_nonneg φ x
  have h2ε : 2 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹ := by linarith
  have h := 𝒩.N_le_of_pow_le_mul (x := x) (a := 2 * tnorm φ x / φ 1) h2ε (by linarith)
    (by positivity) (by rw [div_le_iff₀ hp0]; linarith) fun m _ hma => by
      have hms : (m : ℝ) * tnorm φ x ≤ φ 1 / 2 := by
        rw [mul_div_assoc', div_le_one hp0] at hma; linarith
      have h1 : |ldiff (x⁻¹ ^ m) φ 1| ≤ tnorm φ (x⁻¹ ^ m) := abs_ldiff_le_tnorm hB _ 1
      have h2 : tnorm φ (x⁻¹ ^ m) ≤ m * tnorm φ x⁻¹ := tnorm_pow_le hB _ _
      rw [tnorm_inv hB] at h2
      have h3 : ldiff (x⁻¹ ^ m) φ 1 = φ 1 - φ (x ^ m) := by
        simp [ldiff_apply, inv_pow]
      refine (hsupp _ fun h0 => ?_).le
      rw [h3, h0, sub_zero, abs_of_pos hp0] at h1
      linarith
  calc 𝒩.N x ≤ 2 * 𝒩.C * (2 * ε) * (2 * tnorm φ x / φ 1) := h
    _ = 8 * 𝒩.C * ε / φ 1 * tnorm φ x := by ring
include μ in
theorem exists_commutator_le_of_haar (hε : 0 < ε) (hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ 2 * ε}) :
    ∃ K c : ℝ, 0 < c ∧ ∀ g h : G, 𝒩.N g ≤ c → 𝒩.N h ≤ c →
      𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h := by
  set φ := conv μ (𝒩.bumpN ε) (𝒩.bumpN ε) with hφ
  set p := φ 1 with hp
  set K₈ := 10 * 𝒩.C * (μ {g | 𝒩.N g ≤ 2 * ε}).toReal / ε ^ 2 with hK₈
  have hp0 : 0 < p := 𝒩.conv_bumpN_one_pos μ hε hK
  have hK₈0 : 0 ≤ K₈ := by have := 𝒩.C_pos; positivity
  set c := min (ε / 2) (min 1 (p / (8 * K₈ + 1))) with hc
  have hc0 : 0 < c := by positivity
  have hcε : c ≤ ε / 2 := min_le_left _ _
  have hc1 : c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hcp : c ≤ p / (8 * K₈ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨8 * 𝒩.C * ε / p * (2 * K₈), c, hc0, fun g h hg hh => ?_⟩
  have hNg := 𝒩.nonneg g
  have hNh := 𝒩.nonneg h
  have hcomm := 𝒩.tnorm_conv_commutator_le μ hε hε5 hK (hg.trans hcε) (hh.trans hcε)
  rw [← hφ, ← hK₈] at hcomm
  have hsmall : 2 * K₈ * 𝒩.N g * 𝒩.N h ≤ p / 4 := by
    have e1 : 2 * K₈ * 𝒩.N g * 𝒩.N h ≤ 2 * K₈ * c * c := by gcongr
    have e2 : 2 * K₈ * c * c ≤ 2 * K₈ * c := by
      have := mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ 2 * K₈ * c)
      linarith
    have e3 : 2 * K₈ * c ≤ 2 * K₈ * (p / (8 * K₈ + 1)) := by gcongr
    have e4 : 2 * K₈ * (p / (8 * K₈ + 1)) ≤ p / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h1 := 𝒩.N_le_tnorm μ hε hε5 hK (x := g⁻¹ * h⁻¹ * g * h) (by
    rw [← hφ, ← hp]; linarith)
  rw [← hφ, ← hp] at h1
  have hcoef : 0 ≤ 8 * 𝒩.C * ε / p := by have := 𝒩.C_pos; positivity
  calc 𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ 8 * 𝒩.C * ε / p * tnorm φ (g⁻¹ * h⁻¹ * g * h) := h1
    _ ≤ 8 * 𝒩.C * ε / p * (2 * K₈ * 𝒩.N g * 𝒩.N h) := by gcongr
    _ = 8 * 𝒩.C * ε / p * (2 * K₈) * 𝒩.N g * 𝒩.N h := by ring
end Haar
variable [IsTopologicalGroup G] [LocallyCompactSpace G]
theorem exists_commutator_le :
    ∃ K c : ℝ, 0 < c ∧ ∀ g h : G, 𝒩.N g ≤ c → 𝒩.N h ≤ c →
      𝒩.N (g⁻¹ * h⁻¹ * g * h) ≤ K * 𝒩.N g * 𝒩.N h := by
  borelize G
  obtain ⟨r₀, hr₀, hK₀⟩ := 𝒩.exists_isCompact_le
  have hδ : 0 < (2 * 𝒩.C ^ 2)⁻¹ := by have := 𝒩.C_pos; positivity
  set ε := min (r₀ / 2) ((2 * 𝒩.C ^ 2)⁻¹ / 5) with hε
  have hε0 : 0 < ε := by positivity
  have hε5 : 5 * ε ≤ (2 * 𝒩.C ^ 2)⁻¹ := by
    have := min_le_right (r₀ / 2) ((2 * 𝒩.C ^ 2)⁻¹ / 5); linarith
  have hεr : 2 * ε ≤ r₀ := by
    have := min_le_left (r₀ / 2) ((2 * 𝒩.C ^ 2)⁻¹ / 5); linarith
  exact 𝒩.exists_commutator_le_of_haar (Measure.haar : Measure G) hε0 hε5
    (𝒩.isCompact_setOf_le_of_le hK₀ hεr)
include 𝒩 in
theorem exists_gleasonNorm_N_eq : ∃ 𝒢 : GleasonNorm G, 𝒢.N = 𝒩.N := by
  obtain ⟨K, c, hc, h⟩ := 𝒩.exists_commutator_le
  exact ⟨𝒩.toGleasonNorm hc h, rfl⟩
include 𝒩 in
theorem nonempty_gleasonNorm : Nonempty (GleasonNorm G) :=
  let ⟨𝒢, _⟩ := 𝒩.exists_gleasonNorm_N_eq
  ⟨𝒢⟩
end WeakGleasonNorm
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
namespace GleasonNorm
variable {G : Type*} [Group G] [TopologicalSpace G] (𝒢 : GleasonNorm G)
theorem N_conj_le {g h : G} (hg : 𝒢.N g ≤ 𝒢.C⁻¹) (hh : 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.N (h * g * h⁻¹) ≤ (1 + 𝒢.C * 𝒢.N h) * 𝒢.N g := by
  have h1 := 𝒢.commutator g h⁻¹ hg (by rwa [𝒢.N_inv])
  have h2 := 𝒢.mul_le g (g⁻¹ * h⁻¹⁻¹ * g * h⁻¹)
  rw [show g * (g⁻¹ * h⁻¹⁻¹ * g * h⁻¹) = h * g * h⁻¹ by group] at h2
  rw [𝒢.N_inv] at h1
  nlinarith
theorem N_conj_le' {g h : G} (hg : 𝒢.N g ≤ 𝒢.C⁻¹) (hh : 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.N (h⁻¹ * g * h) ≤ (1 + 𝒢.C * 𝒢.N h) * 𝒢.N g := by
  have := 𝒢.N_conj_le hg (h := h⁻¹) (by rwa [𝒢.N_inv])
  rwa [inv_inv, 𝒢.N_inv] at this
theorem d_mul_right_le {a b k : G} (hab : 𝒢.d a b ≤ 𝒢.C⁻¹) (hk : 𝒢.N k ≤ 𝒢.C⁻¹) :
    𝒢.d (a * k) (b * k) ≤ (1 + 𝒢.C * 𝒢.N k) * 𝒢.d a b := by
  have := 𝒢.N_conj_le' hab hk
  simp only [WeakGleasonNorm.d_def] at this ⊢
  rwa [show (a * k)⁻¹ * (b * k) = k⁻¹ * (a⁻¹ * b) * k by group]
theorem d_conj_le {a b k : G} (hab : 𝒢.d a b ≤ 𝒢.C⁻¹) (hk : 𝒢.N k ≤ 𝒢.C⁻¹) :
    𝒢.d (k * a * k⁻¹) (k * b * k⁻¹) ≤ (1 + 𝒢.C * 𝒢.N k) * 𝒢.d a b := by
  have := 𝒢.N_conj_le hab hk
  simp only [WeakGleasonNorm.d_def] at this ⊢
  rwa [show (k * a * k⁻¹)⁻¹ * (k * b * k⁻¹) = k * (a⁻¹ * b) * k⁻¹ by group]
theorem d_mul_comm_le {g h : G} (hg : 𝒢.N g ≤ 𝒢.C⁻¹) (hh : 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.d (g * h) (h * g) ≤ 𝒢.C * 𝒢.N g * 𝒢.N h := by
  have := 𝒢.commutator h g hh hg
  rw [WeakGleasonNorm.d_def, show (g * h)⁻¹ * (h * g) = h⁻¹ * g⁻¹ * h * g by group]
  linarith
theorem d_step_le {g h : G} {n : ℕ} (hg : ((n : ℝ) + 1) * 𝒢.N g ≤ 𝒢.C⁻¹)
    (hh : ((n : ℝ) + 1) * 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.d (g ^ n * h * h ^ n) (h * g ^ n * h ^ n) ≤ 2 * 𝒢.C * n * 𝒢.N g * 𝒢.N h := by
  have hC := 𝒢.C_pos
  have hx := 𝒢.nonneg g
  have hy := 𝒢.nonneg h
  have hgn := 𝒢.N_pow_le g n
  have hhn := 𝒢.N_pow_le h n
  have hgn0 := 𝒢.nonneg (g ^ n)
  have hhn0 := 𝒢.nonneg (h ^ n)
  have hgnC : 𝒢.N (g ^ n) ≤ 𝒢.C⁻¹ := hgn.trans (by nlinarith)
  have hhnC : 𝒢.N (h ^ n) ≤ 𝒢.C⁻¹ := hhn.trans (by nlinarith)
  have hhC : 𝒢.N h ≤ 𝒢.C⁻¹ := le_trans (by nlinarith) hh
  have hcomm := 𝒢.d_mul_comm_le hgnC hhC
  have hCinv : 𝒢.C * 𝒢.C⁻¹ = 1 := mul_inv_cancel₀ hC.ne'
  have hd : 𝒢.d (g ^ n * h) (h * g ^ n) ≤ 𝒢.C⁻¹ := by
    refine hcomm.trans ?_
    calc 𝒢.C * 𝒢.N (g ^ n) * 𝒢.N h ≤ 𝒢.C * 𝒢.C⁻¹ * 𝒢.C⁻¹ := by gcongr
      _ = 𝒢.C⁻¹ := by rw [hCinv, one_mul]
  have hstep := 𝒢.d_mul_right_le hd hhnC
  have h1 : 1 + 𝒢.C * 𝒢.N (h ^ n) ≤ 2 := by
    have : 𝒢.C * 𝒢.N (h ^ n) ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr
    linarith
  have h2 : 𝒢.C * 𝒢.N (g ^ n) * 𝒢.N h ≤ 𝒢.C * (n * 𝒢.N g) * 𝒢.N h := by gcongr
  calc 𝒢.d (g ^ n * h * h ^ n) (h * g ^ n * h ^ n)
      ≤ (1 + 𝒢.C * 𝒢.N (h ^ n)) * 𝒢.d (g ^ n * h) (h * g ^ n) := hstep
    _ ≤ 2 * (𝒢.C * (n * 𝒢.N g) * 𝒢.N h) := by
        gcongr
        · exact 𝒢.d_nonneg _ _
        · exact hcomm.trans h2
    _ = 2 * 𝒢.C * n * 𝒢.N g * 𝒢.N h := by ring
theorem d_pow_mul_pow_le {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ 𝒢.C⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ 𝒢.C⁻¹) :
    𝒢.d (g ^ n * h ^ n) ((g * h) ^ n) ≤ 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx := 𝒢.nonneg g
    have hy := 𝒢.nonneg h
    have hC := 𝒢.C_pos
    push_cast at hg hh ⊢
    have ih' := ih (by nlinarith) (by nlinarith)
    have hstep := 𝒢.d_step_le hg hh
    have e1 : g ^ (n + 1) * h ^ (n + 1) = g * (g ^ n * h * h ^ n) := by
      rw [pow_succ', pow_succ']; group
    have e2 : g * h * (g ^ n * h ^ n) = g * (h * g ^ n * h ^ n) := by group
    have e3 : (g * h) ^ (n + 1) = g * h * (g * h) ^ n := pow_succ' _ _
    have hmid1 : 𝒢.d (g * (g ^ n * h * h ^ n)) (g * (h * g ^ n * h ^ n)) =
        𝒢.d (g ^ n * h * h ^ n) (h * g ^ n * h ^ n) := 𝒢.d_mul_left _ _ _
    have hmid2 : 𝒢.d (g * (h * g ^ n * h ^ n)) (g * h * (g * h) ^ n) =
        𝒢.d (g ^ n * h ^ n) ((g * h) ^ n) := by
      rw [← e2]; exact 𝒢.d_mul_left _ _ _
    have t1 := 𝒢.d_triangle (g * (g ^ n * h * h ^ n)) (g * (h * g ^ n * h ^ n))
      (g * h * (g * h) ^ n)
    rw [e1, e3]
    have hsq : 2 * 𝒢.C * n * 𝒢.N g * 𝒢.N h + 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h ≤
        2 * 𝒢.C * ((n : ℝ) + 1) ^ 2 * 𝒢.N g * 𝒢.N h := by
      have : 0 ≤ 2 * 𝒢.C * 𝒢.N g * 𝒢.N h := by positivity
      nlinarith
    linarith
theorem d_pow_mul_pow_le_pow {a b : G} {n : ℕ} (ha : (n : ℝ) * 𝒢.N a ≤ 𝒢.C⁻¹)
    (hb : (n : ℝ) * 𝒢.N b ≤ 𝒢.C⁻¹) :
    𝒢.d (a ^ n * b ^ n) ((a * b) ^ n) ≤ 2 * 𝒢.C ^ 3 * 𝒢.N (a ^ n) * 𝒢.N (b ^ n) := by
  have hC := 𝒢.C_pos
  have h1 := 𝒢.escape a n ha
  have h2 := 𝒢.escape b n hb
  have hna : 0 ≤ (n : ℝ) * 𝒢.N a := mul_nonneg (Nat.cast_nonneg n) (𝒢.nonneg a)
  have hnb : 0 ≤ (n : ℝ) * 𝒢.N b := mul_nonneg (Nat.cast_nonneg n) (𝒢.nonneg b)
  refine (𝒢.d_pow_mul_pow_le ha hb).trans ?_
  calc 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N a * 𝒢.N b = 2 * 𝒢.C * ((n : ℝ) * 𝒢.N a) * ((n : ℝ) * 𝒢.N b) := by
        ring
    _ ≤ 2 * 𝒢.C * (𝒢.C * 𝒢.N (a ^ n)) * (𝒢.C * 𝒢.N (b ^ n)) := by
        have := 𝒢.nonneg (a ^ n)
        gcongr
    _ = 2 * 𝒢.C ^ 3 * 𝒢.N (a ^ n) * 𝒢.N (b ^ n) := by ring
private theorem d_pow_aux {h k : G} {n : ℕ} (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hk : (n : ℝ) * 𝒢.N k ≤ 𝒢.C⁻¹) :
    𝒢.d (h ^ n * k ^ n) ((h * k) ^ n) ≤ (n : ℝ) * 𝒢.N k / (2 * 𝒢.C) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hx := 𝒢.nonneg h
  have hy := 𝒢.nonneg k
  have h4 : (4 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := inv_anti₀ hC (by nlinarith)
  have ha := 𝒢.d_pow_mul_pow_le (hh.trans h4) hk
  refine ha.trans ?_
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : 2 * 𝒢.C * (n : ℝ) ^ 2 * 𝒢.N h * 𝒢.N k = 2 * 𝒢.C * (n * 𝒢.N h) * (n * 𝒢.N k) := by
    ring
  rw [e, le_div_iff₀ (by positivity)]
  have hnk : 0 ≤ (n : ℝ) * 𝒢.N k := by positivity
  calc 2 * 𝒢.C * (n * 𝒢.N h) * (n * 𝒢.N k) * (2 * 𝒢.C)
      ≤ 2 * 𝒢.C * (4 * 𝒢.C ^ 2)⁻¹ * (n * 𝒢.N k) * (2 * 𝒢.C) := by gcongr
    _ = n * 𝒢.N k := by field_simp; ring
private theorem small_aux {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹) : (n : ℝ) * 𝒢.N (h⁻¹ * g) ≤ 𝒢.C⁻¹ := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk := 𝒢.mul_le h⁻¹ g
  rw [𝒢.N_inv] at hk
  have h2 : 2 * (4 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hC]
    nlinarith
  calc (n : ℝ) * 𝒢.N (h⁻¹ * g) ≤ n * (𝒢.N h + 𝒢.N g) := by gcongr
    _ ≤ 2 * (4 * 𝒢.C ^ 2)⁻¹ := by linarith
    _ ≤ 𝒢.C⁻¹ := h2
theorem mul_d_le_d_pow {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹) :
    (n : ℝ) * 𝒢.d g h ≤ 2 * 𝒢.C * 𝒢.d (g ^ n) (h ^ n) := by
  have hC := 𝒢.C_pos
  have hsmall := 𝒢.small_aux hg hh
  obtain ⟨k, rfl⟩ : ∃ k, g = h * k := ⟨h⁻¹ * g, by group⟩
  rw [inv_mul_cancel_left] at hsmall
  have haux := 𝒢.d_pow_aux hh hsmall
  have hesc := 𝒢.escape' hsmall
  have t := 𝒢.d_triangle (h ^ n) ((h * k) ^ n) (h ^ n * k ^ n)
  rw [𝒢.d_self_mul, 𝒢.d_comm ((h * k) ^ n)] at t
  rw [𝒢.d_mul_self, 𝒢.d_comm ((h * k) ^ n)]
  have h1 : (n : ℝ) * 𝒢.N k / (2 * 𝒢.C) ≤ 𝒢.d (h ^ n) ((h * k) ^ n) := by
    have : (n : ℝ) * 𝒢.N k / 𝒢.C = 2 * ((n : ℝ) * 𝒢.N k / (2 * 𝒢.C)) := by
      field_simp
    linarith
  rwa [div_le_iff₀ (by positivity), mul_comm (𝒢.d _ _)] at h1
theorem d_pow_le_mul_d {g h : G} {n : ℕ} (hg : (n : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹)
    (hh : (n : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹) :
    𝒢.d (g ^ n) (h ^ n) ≤ 2 * n * 𝒢.d g h := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hsmall := 𝒢.small_aux hg hh
  obtain ⟨k, rfl⟩ : ∃ k, g = h * k := ⟨h⁻¹ * g, by group⟩
  rw [inv_mul_cancel_left] at hsmall
  have haux := 𝒢.d_pow_aux hh hsmall
  have hkn := 𝒢.N_pow_le k n
  have t := 𝒢.d_triangle (h ^ n) (h ^ n * k ^ n) ((h * k) ^ n)
  rw [𝒢.d_self_mul] at t
  rw [𝒢.d_mul_self, 𝒢.d_comm]
  have hnk : 0 ≤ (n : ℝ) * 𝒢.N k := mul_nonneg (Nat.cast_nonneg n) (𝒢.nonneg k)
  have h3 : (n : ℝ) * 𝒢.N k / (2 * 𝒢.C) ≤ (n : ℝ) * 𝒢.N k := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  nlinarith
theorem d_pow_pow_mul_pow_le {g h : G} {m n : ℕ}
    (hg : ((m : ℝ) * n) * 𝒢.N g ≤ (8 * 𝒢.C ^ 2)⁻¹) (hh : ((m : ℝ) * n) * 𝒢.N h ≤ (8 * 𝒢.C ^ 2)⁻¹) :
    𝒢.d ((g ^ m * h ^ m) ^ n) ((g * h) ^ (m * n)) ≤
      4 * 𝒢.C * n * (m : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hx := 𝒢.nonneg g
  have hy := 𝒢.nonneg h
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h8 : (8 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := inv_anti₀ hC (by nlinarith)
  have h84 : 2 * (8 * 𝒢.C ^ 2)⁻¹ = (4 * 𝒢.C ^ 2)⁻¹ := by field_simp; norm_num
  have hgm : (m : ℝ) * 𝒢.N g ≤ 𝒢.C⁻¹ :=
    le_trans (by nlinarith [mul_nonneg hm0 hx]) (hg.trans h8)
  have hhm : (m : ℝ) * 𝒢.N h ≤ 𝒢.C⁻¹ :=
    le_trans (by nlinarith [mul_nonneg hm0 hy]) (hh.trans h8)
  have hin := 𝒢.d_pow_mul_pow_le hgm hhm
  have ha : (n : ℝ) * 𝒢.N (g ^ m * h ^ m) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    have := 𝒢.mul_le (g ^ m) (h ^ m)
    have := 𝒢.N_pow_le g m
    have := 𝒢.N_pow_le h m
    calc (n : ℝ) * 𝒢.N (g ^ m * h ^ m) ≤ n * (m * 𝒢.N g + m * 𝒢.N h) := by
          gcongr; linarith
      _ = (m * n) * 𝒢.N g + (m * n) * 𝒢.N h := by ring
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := by linarith
  have hb : (n : ℝ) * 𝒢.N ((g * h) ^ m) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    have := 𝒢.mul_le g h
    have := 𝒢.N_pow_le (g * h) m
    calc (n : ℝ) * 𝒢.N ((g * h) ^ m) ≤ n * (m * (𝒢.N g + 𝒢.N h)) := by
          gcongr; nlinarith
      _ = (m * n) * 𝒢.N g + (m * n) * 𝒢.N h := by ring
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := by linarith
  have hout := 𝒢.d_pow_le_mul_d ha hb
  rw [pow_mul]
  calc 𝒢.d ((g ^ m * h ^ m) ^ n) (((g * h) ^ m) ^ n)
      ≤ 2 * n * 𝒢.d (g ^ m * h ^ m) ((g * h) ^ m) := hout
    _ ≤ 2 * n * (2 * 𝒢.C * (m : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h) := by gcongr
    _ = 4 * 𝒢.C * n * (m : ℝ) ^ 2 * 𝒢.N g * 𝒢.N h := by ring
end GleasonNorm
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace OneParam
section Extend
variable {Φ : ℝ → G} {T : ℝ}
omit [TopologicalSpace G] in
private theorem lh_zero (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t) : Φ 0 = 1 := by
  have h := hadd 0 0 (by simp [hT.le]) (by simp [hT.le]) (by simp [hT.le])
  rw [add_zero] at h
  exact mul_eq_left.1 h.symm
omit [TopologicalSpace G] in
private theorem lh_pow (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    {a : ℝ} (ha : |a| ≤ T) (k : ℕ) (hk : |(k : ℝ) * a| ≤ T) : Φ (k * a) = Φ a ^ k := by
  induction k with
  | zero => simpa using lh_zero hT hadd
  | succ k ih =>
    have hk' : |(k : ℝ) * a| ≤ T := by
      refine le_trans ?_ hk
      rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
      gcongr; linarith
    rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ hk' ha (by simpa [add_mul] using hk), ih hk',
      pow_succ]
omit [TopologicalSpace G] in
private theorem lh_root (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    {t : ℝ} {m m' : ℕ} (hm : 1 ≤ m) (hm' : 1 ≤ m') (ht : |t| ≤ m * T) (ht' : |t| ≤ m' * T) :
    Φ (t / m) ^ m = Φ (t / m') ^ m' := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm0' : (0 : ℝ) < m' := by exact_mod_cast hm'
  have key : ∀ {p q : ℕ} (hp : (0 : ℝ) < p) (hq : (0 : ℝ) < q), |t| ≤ p * T →
      Φ (t / p) = Φ (t / (p * q)) ^ q := by
    intro p q hp hq htp
    have h1 : |t / p| ≤ T := by rw [abs_div, Nat.abs_cast, div_le_iff₀ hp]; linarith
    have h2 : |t / (p * q)| ≤ T := by
      refine le_trans ?_ h1
      rw [abs_div, abs_div, Nat.abs_cast, abs_mul, Nat.abs_cast, Nat.abs_cast]
      apply div_le_div_of_nonneg_left (abs_nonneg t) hp
      have : (1 : ℝ) ≤ q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h; simp at hq
        · exact_mod_cast h
      nlinarith
    have h3 : (q : ℝ) * (t / (p * q)) = t / p := by field_simp
    rw [← lh_pow hT hadd h2 q (by rwa [h3]), h3]
  rw [key hm0 hm0' ht, key hm0' hm0 ht', ← pow_mul, ← pow_mul, mul_comm (m : ℝ), mul_comm m']
omit [TopologicalSpace G] in
def extendFun (Φ : ℝ → G) (T : ℝ) (t : ℝ) : G :=
  Φ (t / (⌈|t| / T⌉₊ + 1 : ℕ)) ^ (⌈|t| / T⌉₊ + 1)
private theorem le_extend_index (hT : 0 < T) (t : ℝ) : |t| ≤ ((⌈|t| / T⌉₊ + 1 : ℕ) : ℝ) * T := by
  have := Nat.le_ceil (|t| / T)
  rw [div_le_iff₀ hT] at this
  push_cast
  nlinarith
omit [TopologicalSpace G] in
private theorem extendFun_eq (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    {t : ℝ} {m : ℕ} (hm : 1 ≤ m) (ht : |t| ≤ m * T) : extendFun Φ T t = Φ (t / m) ^ m :=
  lh_root hT hadd (Nat.le_add_left 1 _) hm (le_extend_index hT t) ht
theorem exists_extend [ContinuousMul G] (hT : 0 < T)
    (hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t)
    (hc : ContinuousOn Φ (Set.Icc (-T) T)) : ∃ X : OneParam G, Set.EqOn X Φ (Set.Icc (-T) T) := by
  have hmap : ∀ s t, extendFun Φ T (s + t) = extendFun Φ T s * extendFun Φ T t := by
    intro s t
    set m : ℕ := ⌈(|s| + |t|) / T⌉₊ + 1 with hm_def
    have hm1 : 1 ≤ m := Nat.le_add_left 1 _
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    have hst : |s| + |t| ≤ m * T := by
      have := Nat.le_ceil ((|s| + |t|) / T)
      rw [div_le_iff₀ hT] at this
      rw [hm_def]; push_cast; nlinarith
    have hs : |s| ≤ m * T := by linarith [abs_nonneg t]
    have ht : |t| ≤ m * T := by linarith [abs_nonneg s]
    have hst' : |s + t| ≤ m * T := (abs_add_le s t).trans hst
    have hsm : |s / m| ≤ T := by rw [abs_div, Nat.abs_cast, div_le_iff₀ hm0]; linarith
    have htm : |t / m| ≤ T := by rw [abs_div, Nat.abs_cast, div_le_iff₀ hm0]; linarith
    have hstm : |s / m + t / m| ≤ T := by
      rw [← add_div, abs_div, Nat.abs_cast, div_le_iff₀ hm0]; linarith
    have hcomm : Commute (Φ (s / m)) (Φ (t / m)) := by
      rw [Commute, SemiconjBy, ← hadd _ _ hsm htm hstm, ← hadd _ _ htm hsm (by rwa [add_comm]),
        add_comm]
    rw [extendFun_eq hT hadd hm1 hst', extendFun_eq hT hadd hm1 hs, extendFun_eq hT hadd hm1 ht,
      add_div, hadd _ _ hsm htm hstm, hcomm.mul_pow]
  have hcont : Continuous (extendFun Φ T) := by
    refine continuous_iff_continuousAt.2 fun t₀ => ?_
    set k : ℕ := ⌈|t₀| / T⌉₊ + 1 with hk_def
    have hk1 : 1 ≤ k := Nat.le_add_left 1 _
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have ht₀ : |t₀| < k * T := by
      have := Nat.le_ceil (|t₀| / T)
      rw [div_le_iff₀ hT] at this
      rw [hk_def]; push_cast; nlinarith
    have hev : ∀ᶠ t in 𝓝 t₀, extendFun Φ T t = Φ (t / k) ^ k := by
      have hopen : IsOpen {t : ℝ | |t| < k * T} := isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds ht₀] with t ht
      exact extendFun_eq hT hadd hk1 ht.le
    have hin : t₀ / k ∈ Set.Ioo (-T) T := by
      rw [Set.mem_Ioo, ← abs_lt, abs_div, Nat.abs_cast, div_lt_iff₀ hk0]; linarith
    have hΦ : ContinuousAt Φ (t₀ / k) :=
      hc.continuousAt (Icc_mem_nhds hin.1 hin.2)
    have hdiv : ContinuousAt (fun t : ℝ => t / k) t₀ := (continuous_id.div_const _).continuousAt
    exact ((ContinuousAt.comp (g := Φ) (f := fun t : ℝ => t / (k : ℝ)) (x := t₀) hΦ hdiv).pow
      k).congr (hev.mono fun _ h => h.symm)
  refine ⟨⟨extendFun Φ T, hmap, hcont⟩, fun t ht => ?_⟩
  have ht' : |t| ≤ ((1 : ℕ) : ℝ) * T := by rw [Nat.cast_one, one_mul, abs_le]; exact ht
  simp only [coe_mk]
  rw [extendFun_eq hT hadd le_rfl ht']
  simp
end Extend
end OneParam
namespace WeakGleasonNorm
variable (𝒩 : WeakGleasonNorm G)
theorem oneParam_lipschitz (X : OneParam G) :
    ∃ T > 0, ∃ L ≥ 0, ∀ t, |t| ≤ T → 𝒩.N (X t) ≤ L * |t| := by
  set δ : ℝ := (2 * 𝒩.C ^ 2)⁻¹ with hδ_def
  have hC := 𝒩.C_pos
  have hδ : 0 < δ := by positivity
  have hcont : Continuous fun t => 𝒩.N (X t) := 𝒩.continuous.comp X.continuous
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1 hcont.continuousAt δ hδ
  refine ⟨ρ / 2, half_pos hρ, 2 * 𝒩.C * δ / (ρ / 2), by positivity, fun t ht => ?_⟩
  have hsmall : ∀ s : ℝ, |s| ≤ ρ / 2 → 𝒩.N (X s) ≤ δ := fun s hs => by
    have := hball (x := s) (by rw [Real.dist_eq, sub_zero]; linarith)
    rw [Real.dist_eq, OneParam.map_zero, 𝒩.N_one, sub_zero, abs_of_nonneg (𝒩.nonneg _)] at this
    exact this.le
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have hta : 0 < |t| := abs_pos.2 ht0
  set n : ℕ := ⌊(ρ / 2) / |t|⌋₊ with hn_def
  have hn1 : 1 ≤ n := by
    rw [hn_def, Nat.one_le_floor_iff, le_div_iff₀ hta]; linarith
  have hnt : (n : ℝ) * |t| ≤ ρ / 2 := by
    have := Nat.floor_le (div_nonneg (half_pos hρ).le hta.le : 0 ≤ (ρ / 2) / |t|)
    rw [← hn_def, le_div_iff₀ hta] at this; exact this
  have hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒩.N (X t ^ k) ≤ δ := fun k _ hk => by
    rw [← OneParam.map_natCast_mul]
    refine hsmall _ ?_
    rw [abs_mul, Nat.abs_cast]
    exact le_trans (by gcongr) hnt
  have hesc := 𝒩.N_le_of_pow_le le_rfl hn1 hx
  have hlt : (ρ / 2) / |t| < n + 1 := Nat.lt_floor_add_one _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hta] at hlt
  refine hesc.trans ?_
  rw [div_le_iff₀ hn0]
  have hCδ : 0 ≤ 𝒩.C * δ := by positivity
  have key : ρ / 2 ≤ 2 * |t| * n := by nlinarith
  calc 𝒩.C * δ = 𝒩.C * δ / (ρ / 2) * (ρ / 2) := by field_simp
    _ ≤ 𝒩.C * δ / (ρ / 2) * (2 * |t| * n) := by gcongr
    _ = 2 * 𝒩.C * δ / (ρ / 2) * |t| * n := by ring
theorem _root_.HSFormal.GY.exists_tendsto_ultrafilter_of_isCompact {X : Type*}
    [TopologicalSpace X] {ι : Type*} (𝒰 : Ultrafilter ι) {K : Set X} (hK : IsCompact K)
    {f : ι → X} (hf : ∀ᶠ i in (𝒰 : Filter ι), f i ∈ K) :
    ∃ y ∈ K, Tendsto f 𝒰 (𝓝 y) := by
  obtain ⟨y, hyK, hy⟩ := hK.ultrafilter_le_nhds (𝒰.map f)
    (by rw [Ultrafilter.coe_map, Filter.le_principal_iff]; exact hf)
  exact ⟨y, hyK, by rwa [Ultrafilter.coe_map] at hy⟩
private theorem N_zpow_le_of_natAbs_le {x : G} {M : ℕ} {δ : ℝ}
    (hx : ∀ j ≤ M, 𝒩.N (x ^ j) ≤ δ) {j : ℤ} (hj : j.natAbs ≤ M) : 𝒩.N (x ^ j) ≤ δ := by
  rcases Int.natAbs_eq j with h | h
  · rw [h, zpow_natCast]; exact hx _ hj
  · rw [h, zpow_neg, zpow_natCast, 𝒩.N_inv]; exact hx _ hj
private theorem natAbs_floor_mul_le {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (M : ℕ) :
    (⌊t * M⌋).natAbs ≤ M := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : -(M : ℝ) ≤ t * M := by nlinarith [ht.1]
  have h2 : t * M ≤ (M : ℝ) := by nlinarith [ht.2]
  have h3 : -(M : ℤ) ≤ ⌊t * M⌋ := Int.le_floor.2 (by push_cast; exact h1)
  have h4 : ⌊t * M⌋ ≤ (M : ℤ) := by
    have := Int.floor_le (t * M)
    exact_mod_cast this.trans h2
  omega
private theorem abs_floor_sub_floor_le (a b : ℝ) : |((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ)| ≤ |a - b| + 1 := by
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  have hb := Int.floor_le b
  have hb' := Int.lt_floor_add_one b
  push_cast
  rw [abs_le]
  constructor
  · have : -(|a - b|) ≤ a - b := neg_abs_le _
    linarith
  · have : a - b ≤ |a - b| := le_abs_self _
    linarith
private theorem floor_add_sub_mem (a b : ℝ) :
    ⌊a + b⌋ - ⌊a⌋ - ⌊b⌋ = 0 ∨ ⌊a + b⌋ - ⌊a⌋ - ⌊b⌋ = 1 := by
  have h1 : ⌊a⌋ + ⌊b⌋ ≤ ⌊a + b⌋ := Int.le_floor_add a b
  have h2 : ⌊a + b⌋ ≤ ⌊a⌋ + ⌊b⌋ + 1 := by
    have ha' := Int.lt_floor_add_one a
    have hb' := Int.lt_floor_add_one b
    have hab := Int.floor_le (a + b)
    have : (⌊a + b⌋ : ℝ) < ⌊a⌋ + ⌊b⌋ + 2 := by linarith
    have : ⌊a + b⌋ < ⌊a⌋ + ⌊b⌋ + 2 := by exact_mod_cast this
    omega
  omega
theorem exists_ultralimit [IsTopologicalGroup G] [T2Space G] {ι : Type*} (𝒰 : Ultrafilter ι)
    (x : ι → G) (M : ι → ℕ) {δ : ℝ} (hM : Tendsto M 𝒰 atTop) (hδ : δ ≤ (2 * 𝒩.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒩.N g ≤ δ}) (hx : ∀ i, ∀ j ≤ M i, 𝒩.N (x i ^ j) ≤ δ) :
    ∃ X : OneParam G,
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, Tendsto (fun i => x i ^ ⌊t * M i⌋) 𝒰 (𝓝 (X t))) ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1, 𝒩.N (X t) ≤ 𝒩.C * δ * |t| := by
  have hC := 𝒩.C_pos
  obtain ⟨i₀⟩ : Nonempty ι := (𝒰 : Filter ι).nonempty_of_neBot
  have hδ0 : 0 ≤ δ := by simpa using hx i₀ 0 (Nat.zero_le _)
  set f : ℝ → ι → G := fun t i => x i ^ ⌊t * M i⌋ with hf_def
  have hM1 : ∀ᶠ i in (𝒰 : Filter ι), 1 ≤ M i := hM.eventually (eventually_ge_atTop 1)
  have hxi : ∀ᶠ i in (𝒰 : Filter ι), 𝒩.N (x i) ≤ 𝒩.C * δ / M i := by
    filter_upwards [hM1] with i hi
    exact 𝒩.N_le_of_pow_le hδ hi fun k _ hk => hx i k hk
  have hMr : Tendsto (fun i => (M i : ℝ)) 𝒰 atTop := tendsto_natCast_atTop_atTop.comp hM
  have hε : Tendsto (fun i => 𝒩.C * δ / M i) 𝒰 (𝓝 0) := hMr.const_div_atTop _
  have hx1 : Tendsto x 𝒰 (𝓝 1) := by
    rw [𝒩.tendsto_nhds_one_iff]
    refine squeeze_zero' (Eventually.of_forall fun i => 𝒩.nonneg _) hxi hε
  have hmemK : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ i, f t i ∈ {g | 𝒩.N g ≤ δ} := fun t ht i =>
    𝒩.N_zpow_le_of_natAbs_le (hx i) (natAbs_floor_mul_le ht (M i))
  have hex : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∃ y, Tendsto (f t) 𝒰 (𝓝 y) := fun t ht => by
    obtain ⟨y, -, hy⟩ := exists_tendsto_ultrafilter_of_isCompact 𝒰 hK
      (Eventually.of_forall (hmemK t ht))
    exact ⟨y, hy⟩
  set Φ : ℝ → G := fun t => @limUnder _ _ _ ⟨1⟩ (𝒰 : Filter ι) (f t) with hΦ_def
  have hlim : ∀ t ∈ Set.Icc (-1 : ℝ) 1, Tendsto (f t) 𝒰 (𝓝 (Φ t)) := fun t ht => by
    obtain ⟨y, hy⟩ := hex t ht
    rw [hΦ_def]; simp only; rw [hy.limUnder_eq]; exact hy
  have hΦ0 : Φ 0 = 1 := by
    have : Tendsto (f 0) 𝒰 (𝓝 1) := by simp [hf_def]
    exact tendsto_nhds_unique (hlim 0 ⟨by norm_num, by norm_num⟩) this
  have hlip : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      𝒩.N ((Φ s)⁻¹ * Φ t) ≤ 𝒩.C * δ * |t - s| := by
    intro s hs t ht
    have hT : Tendsto (fun i => 𝒩.N ((f s i)⁻¹ * f t i)) 𝒰 (𝓝 (𝒩.N ((Φ s)⁻¹ * Φ t))) :=
      (𝒩.continuous.tendsto _).comp ((hlim s hs).inv.mul (hlim t ht))
    have hB : Tendsto (fun i => 𝒩.C * δ * |t - s| + 𝒩.C * δ / M i) 𝒰
        (𝓝 (𝒩.C * δ * |t - s| + 0)) := tendsto_const_nhds.add hε
    rw [add_zero] at hB
    refine le_of_tendsto_of_tendsto hT hB ?_
    filter_upwards [hxi, hM1] with i hi hi1
    have hMi : (0 : ℝ) < M i := by exact_mod_cast hi1
    have e : (f s i)⁻¹ * f t i = x i ^ (⌊t * M i⌋ - ⌊s * M i⌋) := by
      simp only [hf_def]; rw [← zpow_neg, ← zpow_add, neg_add_eq_sub]
    rw [e]
    refine (𝒩.N_zpow_le _ _).trans ?_
    have h1 := abs_floor_sub_floor_le (t * M i) (s * M i)
    rw [← sub_mul, abs_mul, Nat.abs_cast] at h1
    calc |((⌊t * M i⌋ - ⌊s * M i⌋ : ℤ) : ℝ)| * 𝒩.N (x i)
        ≤ (|t - s| * M i + 1) * (𝒩.C * δ / M i) := by
          gcongr
          exact 𝒩.nonneg _
      _ = 𝒩.C * δ * |t - s| + 𝒩.C * δ / M i := by field_simp
  have hadd : ∀ s t, |s| ≤ 1 → |t| ≤ 1 → |s + t| ≤ 1 → Φ (s + t) = Φ s * Φ t := by
    intro s t hs ht hst
    replace hs : s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 hs
    replace ht : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 ht
    replace hst : s + t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 hst
    have he : ∀ i, f (s + t) i = f s i * f t i * x i ^ (⌊s * M i + t * M i⌋ - ⌊s * M i⌋ -
        ⌊t * M i⌋) := fun i => by
      simp only [hf_def, add_mul]
      rw [← zpow_add, ← zpow_add]; congr 1; ring
    have hsmall : Tendsto (fun i => x i ^ (⌊s * M i + t * M i⌋ - ⌊s * M i⌋ - ⌊t * M i⌋)) 𝒰
        (𝓝 1) := by
      have hNx : Tendsto (fun i => 𝒩.N (x i)) 𝒰 (𝓝 0) := 𝒩.tendsto_nhds_one_iff.1 hx1
      rw [𝒩.tendsto_nhds_one_iff]
      refine squeeze_zero (fun i => 𝒩.nonneg _) (fun i => ?_) hNx
      rcases floor_add_sub_mem (s * M i) (t * M i) with h | h
      · rw [h, zpow_zero, 𝒩.N_one]; exact 𝒩.nonneg _
      · rw [h, zpow_one]
    have h1 : Tendsto (f (s + t)) 𝒰 (𝓝 (Φ s * Φ t * 1)) := by
      have hfun : f (s + t) = fun i => f s i * f t i * x i ^ (⌊s * M i + t * M i⌋ - ⌊s * M i⌋ -
          ⌊t * M i⌋) := funext he
      rw [hfun]
      exact ((hlim s hs).mul (hlim t ht)).mul hsmall
    rw [mul_one] at h1
    exact tendsto_nhds_unique (hlim (s + t) hst) h1
  have hcont : ContinuousOn Φ (Set.Icc (-1) 1) := by
    intro s hs
    have h1 : Tendsto (fun t => (Φ s)⁻¹ * Φ t) (𝓝[Set.Icc (-1) 1] s) (𝓝 1) := by
      rw [𝒩.tendsto_nhds_one_iff]
      have hz : Tendsto (fun t => 𝒩.C * δ * |t - s|) (𝓝[Set.Icc (-1) 1] s) (𝓝 0) := by
        have : Tendsto (fun t => 𝒩.C * δ * |t - s|) (𝓝 s) (𝓝 (𝒩.C * δ * |s - s|)) :=
          ((continuous_id.sub continuous_const).abs.const_mul _).tendsto s
        simpa using this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (Eventually.of_forall fun t => 𝒩.nonneg _) ?_ hz
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hlip s hs t ht
    have h2 := (tendsto_const_nhds (x := Φ s)).mul h1
    simp only [mul_inv_cancel_left, mul_one] at h2
    exact h2
  obtain ⟨X, hX⟩ := OneParam.exists_extend one_pos hadd hcont
  refine ⟨X, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hX ht]; exact hlim t ht
  · rw [hX ht]
    simpa [hΦ0] using hlip 0 ⟨by norm_num, by norm_num⟩ t ht
theorem exists_ultralimit_oneParam [IsTopologicalGroup G] [T2Space G] {ι : Type*}
    (𝒰 : Ultrafilter ι) (X : ι → OneParam G) {T L : ℝ} (hT : 0 < T)
    (hK : IsCompact {g | 𝒩.N g ≤ L * T}) (hX : ∀ i t, |t| ≤ T → 𝒩.N (X i t) ≤ L * |t|) :
    ∃ Y : OneParam G, (∀ t ∈ Set.Icc (-T) T, Tendsto (fun i => X i t) 𝒰 (𝓝 (Y t))) ∧
      ∀ t ∈ Set.Icc (-T) T, 𝒩.N (Y t) ≤ L * |t| := by
  obtain ⟨i₀⟩ : Nonempty ι := (𝒰 : Filter ι).nonempty_of_neBot
  have hL : 0 ≤ L := by
    have h := hX i₀ T (by rw [abs_of_pos hT])
    rw [abs_of_pos hT] at h
    exact nonneg_of_mul_nonneg_left ((𝒩.nonneg _).trans h) hT
  have hex : ∀ t ∈ Set.Icc (-T) T, ∃ y, Tendsto (fun i => X i t) 𝒰 (𝓝 y) := fun t ht => by
    have ht' : |t| ≤ T := abs_le.2 ht
    obtain ⟨y, -, hy⟩ := exists_tendsto_ultrafilter_of_isCompact 𝒰 hK
      (Eventually.of_forall fun i => show 𝒩.N (X i t) ≤ L * T from
        (hX i t ht').trans (by gcongr))
    exact ⟨y, hy⟩
  set Φ : ℝ → G := fun t => @limUnder _ _ _ ⟨1⟩ (𝒰 : Filter ι) (fun i => X i t) with hΦ_def
  have hlim : ∀ t ∈ Set.Icc (-T) T, Tendsto (fun i => X i t) 𝒰 (𝓝 (Φ t)) := fun t ht => by
    obtain ⟨y, hy⟩ := hex t ht
    rw [hΦ_def]; simp only; rw [hy.limUnder_eq]; exact hy
  have hbound : ∀ t ∈ Set.Icc (-T) T, 𝒩.N (Φ t) ≤ L * |t| := fun t ht =>
    le_of_tendsto ((𝒩.continuous.tendsto _).comp (hlim t ht))
      (Eventually.of_forall fun i => hX i t (abs_le.2 ht))
  have hadd : ∀ s t, |s| ≤ T → |t| ≤ T → |s + t| ≤ T → Φ (s + t) = Φ s * Φ t := by
    intro s t hs ht hst
    rw [abs_le] at hs ht hst
    have h1 : Tendsto (fun i => X i (s + t)) 𝒰 (𝓝 (Φ s * Φ t)) := by
      simp only [OneParam.map_add]; exact (hlim s hs).mul (hlim t ht)
    exact tendsto_nhds_unique (hlim (s + t) hst) h1
  have hcont : ContinuousOn Φ (Set.Icc (-T) T) := by
    intro s hs
    have hdiff : ∀ t ∈ Set.Icc (-T) T, |t - s| ≤ T → 𝒩.N ((Φ s)⁻¹ * Φ t) ≤ L * |t - s| := by
      intro t ht hts
      have hT' : Tendsto (fun i => 𝒩.N ((X i s)⁻¹ * X i t)) 𝒰 (𝓝 (𝒩.N ((Φ s)⁻¹ * Φ t))) :=
        (𝒩.continuous.tendsto _).comp ((hlim s hs).inv.mul (hlim t ht))
      refine le_of_tendsto hT' (Eventually.of_forall fun i => ?_)
      rw [← OneParam.map_neg, ← OneParam.map_add, neg_add_eq_sub]
      exact hX i _ hts
    have h1 : Tendsto (fun t => (Φ s)⁻¹ * Φ t) (𝓝[Set.Icc (-T) T] s) (𝓝 1) := by
      rw [𝒩.tendsto_nhds_one_iff]
      have hz : Tendsto (fun t => L * |t - s|) (𝓝[Set.Icc (-T) T] s) (𝓝 0) := by
        have : Tendsto (fun t => L * |t - s|) (𝓝 s) (𝓝 (L * |s - s|)) :=
          ((continuous_id.sub continuous_const).abs.const_mul _).tendsto s
        simpa using this.mono_left nhdsWithin_le_nhds
      have hnear : ∀ᶠ t in 𝓝[Set.Icc (-T) T] s, |t - s| ≤ T := by
        have : ∀ᶠ t in 𝓝 s, |t - s| < T := by
          have hc : Continuous fun t : ℝ => |t - s| := (continuous_id.sub continuous_const).abs
          exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hT))
        exact (this.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
      refine squeeze_zero' (Eventually.of_forall fun t => 𝒩.nonneg _) ?_ hz
      filter_upwards [self_mem_nhdsWithin, hnear] with t ht hts
      exact hdiff t ht hts
    have h2 := (tendsto_const_nhds (x := Φ s)).mul h1
    simp only [mul_inv_cancel_left, mul_one] at h2
    exact h2
  obtain ⟨Y, hY⟩ := OneParam.exists_extend hT hadd hcont
  exact ⟨Y, fun t ht => by rw [hY ht]; exact hlim t ht,
    fun t ht => by rw [hY ht]; exact hbound t ht⟩
end WeakGleasonNorm
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace OneParam
def one : OneParam G where
  toFun _ := 1
  map_add' _ _ := (mul_one 1).symm
  continuous' := continuous_const
@[simp] theorem one_apply (t : ℝ) : (one : OneParam G) t = 1 := rfl
def rescale (c : ℝ) (X : OneParam G) : OneParam G where
  toFun t := X (c * t)
  map_add' s t := by rw [mul_add, map_add]
  continuous' := X.continuous.comp (continuous_const.mul continuous_id)
@[simp] theorem rescale_apply (c : ℝ) (X : OneParam G) (t : ℝ) : rescale c X t = X (c * t) := rfl
def conj [ContinuousMul G] (g : G) (X : OneParam G) : OneParam G where
  toFun t := g * X t * g⁻¹
  map_add' s t := by rw [map_add]; group
  continuous' := (continuous_const.mul X.continuous).mul continuous_const
@[simp] theorem conj_apply [ContinuousMul G] (g : G) (X : OneParam G) (t : ℝ) :
    conj g X t = g * X t * g⁻¹ := rfl
def trotterSeq (X Y : OneParam G) (n : ℕ) (t : ℝ) : G := (X (t / n) * Y (t / n)) ^ n
theorem trotterSeq_def (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq X Y n t = (X (t / n) * Y (t / n)) ^ n := rfl
@[simp] theorem trotterSeq_one (X Y : OneParam G) (t : ℝ) : trotterSeq X Y 1 t = X t * Y t := by
  simp [trotterSeq]
@[simp] theorem trotterSeq_zero_time (X Y : OneParam G) (n : ℕ) : trotterSeq X Y n 0 = 1 := by
  simp [trotterSeq]
theorem trotterSeq_mul (X Y : OneParam G) (k n : ℕ) (t : ℝ) :
    trotterSeq X Y (k * n) t = trotterSeq X Y n (t / k) ^ k := by
  simp only [trotterSeq, ← pow_mul, Nat.cast_mul, div_div]
  rw [mul_comm n k]
theorem trotterSeq_rescale (c : ℝ) (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq (rescale c X) (rescale c Y) n t = trotterSeq X Y n (c * t) := by
  simp only [trotterSeq, rescale_apply, mul_div_assoc]
theorem trotterSeq_neg (X Y : OneParam G) (n : ℕ) (u : ℝ) :
    trotterSeq X Y n (-u) = ((X (u / n))⁻¹ * trotterSeq X Y n u * X (u / n))⁻¹ := by
  rw [trotterSeq_def, trotterSeq_def, neg_div, OneParam.map_neg, OneParam.map_neg]
  have h := conj_pow (a := (X (u / n))⁻¹) (b := X (u / n) * Y (u / n)) (i := n)
  rw [inv_inv] at h
  rw [← h, show (X (u / n))⁻¹ * (X (u / n) * Y (u / n)) * X (u / n) = Y (u / n) * X (u / n) by
    group, ← inv_pow, mul_inv_rev]
theorem continuous_trotterSeq [ContinuousMul G] (X Y : OneParam G) (n : ℕ) :
    Continuous (trotterSeq X Y n) :=
  ((X.continuous.comp (continuous_id.div_const _)).mul
    (Y.continuous.comp (continuous_id.div_const _))).pow n
def IsTrotterSum (X Y Z : OneParam G) : Prop :=
  ∃ T > 0, ∀ t ∈ Set.Icc (-T) T, Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (Z t))
theorem IsTrotterSum.unique [T2Space G] {X Y Z Z' : OneParam G} (h : IsTrotterSum X Y Z)
    (h' : IsTrotterSum X Y Z') : Z = Z' := by
  obtain ⟨T, hT, hZ⟩ := h
  obtain ⟨T', hT', hZ'⟩ := h'
  refine ext_of_eqOn (lt_min hT hT') fun t ht => ?_
  have h1 : t ∈ Set.Icc (-T) T :=
    ⟨le_trans (neg_le_neg (min_le_left _ _)) ht.1, ht.2.trans (min_le_left _ _)⟩
  have h2 : t ∈ Set.Icc (-T') T' :=
    ⟨le_trans (neg_le_neg (min_le_right _ _)) ht.1, ht.2.trans (min_le_right _ _)⟩
  exact tendsto_nhds_unique (hZ t h1) (hZ' t h2)
def add (X Y : OneParam G) : OneParam G := by
  classical
  exact if h : ∃ Z, IsTrotterSum X Y Z then h.choose else X
theorem isTrotterSum_add {X Y : OneParam G} (h : ∃ Z, IsTrotterSum X Y Z) :
    IsTrotterSum X Y (add X Y) := by
  classical
  simp only [add, h, ↓reduceDIte]
  exact h.choose_spec
theorem add_eq_of_isTrotterSum [T2Space G] {X Y Z : OneParam G} (h : IsTrotterSum X Y Z) :
    add X Y = Z :=
  (isTrotterSum_add ⟨Z, h⟩).unique h
theorem IsTrotterSum.rescale {X Y Z : OneParam G} (h : IsTrotterSum X Y Z) {c : ℝ} (hc : c ≠ 0) :
    IsTrotterSum (rescale c X) (rescale c Y) (rescale c Z) := by
  obtain ⟨T, hT, hZ⟩ := h
  have hc' : 0 < |c| := abs_pos.2 hc
  refine ⟨T / |c|, div_pos hT hc', fun t ht => ?_⟩
  have hct : c * t ∈ Set.Icc (-T) T := by
    rw [Set.mem_Icc, ← abs_le] at ht ⊢
    rw [abs_mul]
    rwa [le_div_iff₀ hc', mul_comm] at ht
  simpa only [trotterSeq_rescale, rescale_apply] using hZ _ hct
end OneParam
namespace GleasonNorm
open OneParam
variable (𝒢 : GleasonNorm G)
private theorem inv8_le_inv : (8 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := by
  have := 𝒢.one_le_C
  exact inv_anti₀ 𝒢.C_pos (by nlinarith)
private theorem two_mul_inv8 : 2 * (8 * 𝒢.C ^ 2)⁻¹ = (4 * 𝒢.C ^ 2)⁻¹ := by
  have := 𝒢.C_pos
  field_simp
  norm_num
variable {X Y : OneParam G} {T L : ℝ}
theorem d_trotterSeq_mul_le (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    𝒢.d (trotterSeq X Y n t) (trotterSeq X Y (n * m) t) ≤ 4 * 𝒢.C * L ^ 2 * t ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hC := 𝒢.C_pos
  set s : ℝ := t / ((n * m : ℕ) : ℝ) with hs_def
  have hs_eq : s = t / (n * m) := by rw [hs_def]; push_cast; ring
  have habs : |s| = |t| / (n * m) := by rw [hs_eq, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
  have hsT : |s| ≤ T := by
    rw [habs]; exact (div_le_self (abs_nonneg t) (by nlinarith)).trans ht
  have hg := hX s hsT
  have hh := hY s hsT
  rw [habs] at hg hh
  have hLt : L * |t| ≤ (8 * 𝒢.C ^ 2)⁻¹ := le_trans (by gcongr) hLT
  have hmn : (m : ℝ) * n * (L * (|t| / (n * m))) = L * |t| := by field_simp
  have hg' : ((m : ℝ) * n) * 𝒢.N (X s) ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    calc ((m : ℝ) * n) * 𝒢.N (X s) ≤ (m * n) * (L * (|t| / (n * m))) := by gcongr
      _ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [hmn]; exact hLt
  have hh' : ((m : ℝ) * n) * 𝒢.N (Y s) ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    calc ((m : ℝ) * n) * 𝒢.N (Y s) ≤ (m * n) * (L * (|t| / (n * m))) := by gcongr
      _ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [hmn]; exact hLt
  have key := 𝒢.d_pow_pow_mul_pow_le hg' hh'
  have e1 : X s ^ m = X (t / n) := by
    rw [← map_natCast_mul, hs_eq]; congr 1; field_simp
  have e2 : Y s ^ m = Y (t / n) := by
    rw [← map_natCast_mul, hs_eq]; congr 1; field_simp
  have e3 : (X s * Y s) ^ (m * n) = trotterSeq X Y (n * m) t := by
    rw [trotterSeq, mul_comm m n]
  rw [e1, e2, e3] at key
  refine key.trans ?_
  have hX0 := 𝒢.nonneg (X s)
  have hY0 := 𝒢.nonneg (Y s)
  calc 4 * 𝒢.C * n * (m : ℝ) ^ 2 * 𝒢.N (X s) * 𝒢.N (Y s)
      ≤ 4 * 𝒢.C * n * (m : ℝ) ^ 2 * (L * (|t| / (n * m))) * (L * (|t| / (n * m))) := by
        gcongr
    _ = 4 * 𝒢.C * L ^ 2 * |t| ^ 2 / n := by field_simp
    _ = 4 * 𝒢.C * L ^ 2 * t ^ 2 / n := by rw [sq_abs]
theorem d_trotterSeq_le (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    𝒢.d (trotterSeq X Y n t) (trotterSeq X Y m t) ≤
      4 * 𝒢.C * L ^ 2 * t ^ 2 / n + 4 * 𝒢.C * L ^ 2 * t ^ 2 / m := by
  have h1 := 𝒢.d_trotterSeq_mul_le hL hX hY hLT ht hn hm
  have h2 := 𝒢.d_trotterSeq_mul_le hL hX hY hLT ht hm hn
  rw [mul_comm m n, 𝒢.d_comm] at h2
  linarith [𝒢.d_triangle (trotterSeq X Y n t) (trotterSeq X Y (n * m) t) (trotterSeq X Y m t)]
theorem d_trotterSeq_time_le (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {p : ℕ}
    (hp : 1 ≤ p) {u u' : ℝ} (hu : |u| ≤ T) (hu' : |u'| ≤ T) (huu : |u - u'| ≤ T) :
    𝒢.d (trotterSeq X Y p u) (trotterSeq X Y p u') ≤ 6 * L * |u - u'| := by
  have hC := 𝒢.C_pos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h8 := 𝒢.inv8_le_inv
  set a := X (u / p)
  set b := Y (u / p)
  set a' := X (u' / p)
  set b' := Y (u' / p)
  have hsmall : ∀ w : ℝ, |w| ≤ T → |w / p| ≤ T ∧ |w / p| = |w| / p := fun w hw => by
    rw [abs_div, Nat.abs_cast]; exact ⟨(div_le_self (abs_nonneg w) hp1).trans hw, rfl⟩
  have hdiff : ∀ Z : OneParam G, (∀ s, |s| ≤ T → 𝒢.N (Z s) ≤ L * |s|) →
      𝒢.d (Z (u / p)) (Z (u' / p)) ≤ L * |u - u'| / p := fun Z hZ => by
    have e : (Z (u / p))⁻¹ * Z (u' / p) = Z ((u' - u) / p) := by
      rw [← OneParam.map_neg, ← OneParam.map_add]; congr 1; ring
    rw [WeakGleasonNorm.d_def, e]
    have hw : |u' - u| ≤ T := by rwa [abs_sub_comm]
    obtain ⟨h1, h2⟩ := hsmall _ hw
    refine (hZ _ h1).trans (le_of_eq ?_)
    rw [h2, abs_sub_comm]; ring
  have hda := hdiff X hX
  have hdb := hdiff Y hY
  have hLuu : L * |u - u'| / p ≤ L * T := by
    rw [div_le_iff₀ hp0]
    calc L * |u - u'| ≤ L * T := by gcongr
      _ ≤ L * T * p := le_mul_of_one_le_right (mul_nonneg hL ((abs_nonneg u).trans hu)) hp1
  have hb : 𝒢.N b ≤ L * (|u| / p) := by
    have := hY _ (hsmall u hu).1; rwa [(hsmall u hu).2] at this
  have hbC : 𝒢.N b ≤ 𝒢.C⁻¹ := by
    refine hb.trans (le_trans ?_ (hLT.trans h8))
    gcongr
    exact (div_le_self (abs_nonneg u) hp1).trans hu
  have hdaC : 𝒢.d a a' ≤ 𝒢.C⁻¹ := hda.trans (hLuu.trans (hLT.trans h8))
  have hstep1 := 𝒢.d_mul_right_le hdaC hbC
  have hCb : 1 + 𝒢.C * 𝒢.N b ≤ 2 := by
    have : 𝒢.C * 𝒢.N b ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr
    rw [mul_inv_cancel₀ hC.ne'] at this; linarith
  have hstep2 : 𝒢.d (a' * b) (a' * b') = 𝒢.d b b' := 𝒢.d_mul_left _ _ _
  have hprod : 𝒢.d (a * b) (a' * b') ≤ 3 * (L * |u - u'| / p) := by
    have t1 := 𝒢.d_triangle (a * b) (a' * b) (a' * b')
    have : (1 + 𝒢.C * 𝒢.N b) * 𝒢.d a a' ≤ 2 * (L * |u - u'| / p) := by
      have := 𝒢.d_nonneg a a'
      calc (1 + 𝒢.C * 𝒢.N b) * 𝒢.d a a' ≤ 2 * 𝒢.d a a' := by gcongr
        _ ≤ 2 * (L * |u - u'| / p) := by gcongr
    linarith
  have hNab : ∀ w : ℝ, |w| ≤ T → (p : ℝ) * 𝒢.N (X (w / p) * Y (w / p)) ≤ (4 * 𝒢.C ^ 2)⁻¹ :=
    fun w hw => by
      obtain ⟨h1, h2⟩ := hsmall w hw
      have hx := hX _ h1
      have hy := hY _ h1
      rw [h2] at hx hy
      have hm := 𝒢.mul_le (X (w / p)) (Y (w / p))
      calc (p : ℝ) * 𝒢.N (X (w / p) * Y (w / p)) ≤ p * (L * (|w| / p) + L * (|w| / p)) := by
            gcongr; linarith
        _ = 2 * (L * |w|) := by field_simp; ring
        _ ≤ 2 * (L * T) := by gcongr
        _ ≤ 2 * (8 * 𝒢.C ^ 2)⁻¹ := by gcongr
        _ = (4 * 𝒢.C ^ 2)⁻¹ := 𝒢.two_mul_inv8
  have hout := 𝒢.d_pow_le_mul_d (hNab u hu) (hNab u' hu')
  rw [trotterSeq_def, trotterSeq_def]
  calc 𝒢.d ((a * b) ^ p) ((a' * b') ^ p) ≤ 2 * p * 𝒢.d (a * b) (a' * b') := hout
    _ ≤ 2 * p * (3 * (L * |u - u'| / p)) := by gcongr
    _ = 6 * L * |u - u'| := by field_simp; ring
theorem tendsto_of_tendsto_d [IsTopologicalGroup G] {ι : Type*} {l : Filter ι} {a b : ι → G}
    {z : G} (ha : Tendsto a l (𝓝 z)) (hd : Tendsto (fun i => 𝒢.d (a i) (b i)) l (𝓝 0)) :
    Tendsto b l (𝓝 z) := by
  have h1 : Tendsto (fun i => (a i)⁻¹ * b i) l (𝓝 1) := 𝒢.tendsto_nhds_one_iff.2 hd
  simpa using ha.mul h1
theorem continuous_d_left [IsTopologicalGroup G] (y : G) : Continuous fun x => 𝒢.d x y :=
  𝒢.continuous.comp (continuous_inv.mul continuous_const)
theorem continuous_d_right [IsTopologicalGroup G] (x : G) : Continuous fun y => 𝒢.d x y :=
  𝒢.continuous.comp (continuous_const.mul continuous_id)
theorem N_oneParam_le_of_le {X : OneParam G} {T δ : ℝ} (hT : 0 < T)
    (hδ : δ ≤ (2 * 𝒢.C ^ 2)⁻¹) (hX : ∀ t, |t| ≤ T → 𝒢.N (X t) ≤ δ) :
    ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ 2 * 𝒢.C * δ / T * |s| := by
  have hC := 𝒢.C_pos
  have hδ0 : 0 ≤ δ := by simpa using hX 0 (by simp [hT.le])
  intro s hs
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have hsa : 0 < |s| := abs_pos.2 hs0
  set n : ℕ := ⌊T / |s|⌋₊ with hn_def
  have hn1 : 1 ≤ n := by rw [hn_def, Nat.one_le_floor_iff, le_div_iff₀ hsa]; linarith
  have hns : (n : ℝ) * |s| ≤ T := by
    have := Nat.floor_le (div_nonneg hT.le hsa.le : 0 ≤ T / |s|)
    rw [← hn_def, le_div_iff₀ hsa] at this; exact this
  have hx : ∀ k : ℕ, 1 ≤ k → k ≤ n → 𝒢.N (X s ^ k) ≤ δ := fun k _ hk => by
    rw [← OneParam.map_natCast_mul]
    refine hX _ ?_
    rw [abs_mul, Nat.abs_cast]
    exact le_trans (by gcongr) hns
  have hesc := 𝒢.N_le_of_pow_le hδ hn1 hx
  have hlt : T / |s| < n + 1 := Nat.lt_floor_add_one _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hsa] at hlt
  refine hesc.trans ?_
  rw [div_le_iff₀ hn0]
  have key : T ≤ 2 * |s| * n := by nlinarith
  have hCδ : 0 ≤ 𝒢.C * δ := by positivity
  calc 𝒢.C * δ = 𝒢.C * δ / T * T := by field_simp
    _ ≤ 𝒢.C * δ / T * (2 * |s| * n) := by gcongr
    _ = 2 * 𝒢.C * δ / T * |s| * n := by ring
theorem exists_trotter_of_small [IsTopologicalGroup G] [T2Space G] {X Y : OneParam G} {L : ℝ}
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ 1 → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ 1 → 𝒢.N (Y s) ≤ L * |s|) (hL8 : 2 * L ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒢.N g ≤ 2 * L}) :
    ∃ Z : OneParam G, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (Z t)) := by
  have hC := 𝒢.C_pos
  have hLT : L * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by linarith
  set v : ℕ → G := fun N => X (1 / N) * Y (1 / N) with hv
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hM : Tendsto (fun N : ℕ => N) (𝒰 : Filter ℕ) atTop :=
    (hyperfilter_le_cofinite).trans Nat.cofinite_eq_atTop.le
  have hδ : 2 * L ≤ (2 * 𝒢.C ^ 2)⁻¹ :=
    hL8.trans (inv_anti₀ (by positivity) (by nlinarith))
  have hx : ∀ N : ℕ, ∀ j ≤ N, 𝒢.N (v N ^ j) ≤ 2 * L := by
    intro N j hj
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Nat.le_zero.1 hj, pow_zero, 𝒢.N_one]; linarith
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : |(1 : ℝ) / N| ≤ 1 := by
      rw [abs_div, abs_one, Nat.abs_cast]; exact div_le_one_of_le₀ hN1 hN0.le
    have h2 : |(1 : ℝ) / N| = 1 / N := by rw [abs_div, abs_one, Nat.abs_cast]
    have hxN := hX _ h1
    have hyN := hY _ h1
    rw [h2] at hxN hyN
    have hm := 𝒢.mul_le (X (1 / N)) (Y (1 / N))
    have hj' : (j : ℝ) ≤ N := by exact_mod_cast hj
    calc 𝒢.N (v N ^ j) ≤ j * 𝒢.N (v N) := 𝒢.N_pow_le _ _
      _ ≤ N * (L * (1 / N) + L * (1 / N)) := by
          have := 𝒢.nonneg (v N)
          gcongr
          simp only [hv]; linarith
      _ = 2 * L := by field_simp; ring
  obtain ⟨Z, hZlim, -⟩ := 𝒢.exists_ultralimit 𝒰 v (fun N => N) hM hδ hK hx
  have hpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (Z t)) := by
    rintro t ⟨ht0, ht1⟩
    have htI : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, ht1⟩
    have htT : |t| ≤ 1 := by rw [abs_of_pos ht0]; exact ht1
    set K : ℝ := 4 * 𝒢.C * L ^ 2 * t ^ 2 with hK_def
    set p : ℕ → ℕ := fun N => ⌊t * N⌋₊ with hp_def
    have hpTop : Tendsto p (𝒰 : Filter ℕ) atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_natCast_atTop_atTop.comp hM).const_mul_atTop ht0)
    have hp1 : ∀ᶠ N in (𝒰 : Filter ℕ), 1 ≤ p N := hpTop.eventually (eventually_ge_atTop 1)
    have hN1 : ∀ᶠ N in (𝒰 : Filter ℕ), 1 ≤ N := hM.eventually (eventually_ge_atTop 1)
    have hident : ∀ᶠ N in (𝒰 : Filter ℕ),
        v N ^ ⌊t * (N : ℝ)⌋ = trotterSeq X Y (p N) ((p N : ℝ) / N) := by
      filter_upwards [hp1] with N hN
      have hpN0 : ((p N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show p N ≠ 0 by omega)
      rw [← Int.natCast_floor_eq_floor (by positivity), zpow_natCast, trotterSeq_def]
      simp only [hv]
      congr 3 <;> field_simp
    have h1 : Tendsto (fun N => trotterSeq X Y (p N) ((p N : ℝ) / N)) (𝒰 : Filter ℕ)
        (𝓝 (Z t)) := (hZlim t htI).congr' hident
    have h2 : Tendsto (fun N => 𝒢.d (trotterSeq X Y (p N) ((p N : ℝ) / N))
        (trotterSeq X Y (p N) t)) (𝒰 : Filter ℕ) (𝓝 0) := by
      have hlim : Tendsto (fun N : ℕ => 6 * L / (N : ℝ)) (𝒰 : Filter ℕ) (𝓝 0) :=
        (tendsto_natCast_atTop_atTop.comp hM).const_div_atTop _
      refine squeeze_zero' (Eventually.of_forall fun N => 𝒢.d_nonneg _ _) ?_ hlim
      filter_upwards [hp1, hN1] with N hpN hN
      have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
      have hfl := Nat.floor_le (by positivity : 0 ≤ t * N)
      have hfl' := Nat.lt_floor_add_one (t * N)
      have hpN' : ((p N : ℕ) : ℝ) ≤ t * N := hfl
      have hpN'' : t * N < (p N : ℝ) + 1 := hfl'
      have hp0 : (0 : ℝ) ≤ p N := Nat.cast_nonneg _
      have hu : |(p N : ℝ) / N| ≤ 1 := by
        rw [abs_of_nonneg (by positivity), div_le_one hN0]; nlinarith
      have hdiff : |(p N : ℝ) / N - t| ≤ 1 / N := by
        rw [abs_le]; constructor
        · rw [← sub_nonneg]
          have : (p N : ℝ) / N - t + 1 / N = ((p N : ℝ) + 1 - t * N) / N := by field_simp; ring
          rw [show (p N : ℝ) / N - t - -(1 / N) = (p N : ℝ) / N - t + 1 / N by ring, this]
          exact div_nonneg (by linarith) hN0.le
        · rw [← sub_nonneg]
          have : 1 / N - ((p N : ℝ) / N - t) = (1 + (t * N - p N)) / N := by field_simp; ring
          rw [this]; exact div_nonneg (by linarith) hN0.le
      have hdiff1 : |(p N : ℝ) / N - t| ≤ 1 :=
        hdiff.trans (div_le_one_of_le₀ (by exact_mod_cast hN) hN0.le)
      calc 𝒢.d (trotterSeq X Y (p N) ((p N : ℝ) / N)) (trotterSeq X Y (p N) t)
          ≤ 6 * L * |(p N : ℝ) / N - t| :=
            𝒢.d_trotterSeq_time_le hL hX hY hLT hpN hu htT hdiff1
        _ ≤ 6 * L * (1 / N) := by gcongr
        _ = 6 * L / N := by ring
    have h3 : Tendsto (fun N => trotterSeq X Y (p N) t) (𝒰 : Filter ℕ) (𝓝 (Z t)) :=
      𝒢.tendsto_of_tendsto_d h1 h2
    have hbound : ∀ n : ℕ, 1 ≤ n → 𝒢.d (trotterSeq X Y n t) (Z t) ≤ K / n := by
      intro n hn
      have hR : Tendsto (fun N => K / n + K / (p N : ℝ) + 𝒢.d (trotterSeq X Y (p N) t) (Z t))
          (𝒰 : Filter ℕ) (𝓝 (K / n + 0 + 𝒢.d (Z t) (Z t))) :=
        (tendsto_const_nhds.add ((tendsto_natCast_atTop_atTop.comp hpTop).const_div_atTop K)).add
          ((𝒢.continuous_d_left (Z t)).continuousAt.tendsto.comp h3)
      rw [𝒢.d_self, add_zero, add_zero] at hR
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hR ?_
      filter_upwards [hp1] with N hpN
      have hc := 𝒢.d_trotterSeq_le hL hX hY hLT htT hn hpN
      linarith [𝒢.d_triangle (trotterSeq X Y n t) (trotterSeq X Y (p N) t) (Z t)]
    rw [𝒢.tendsto_nhds_iff]
    refine squeeze_zero' (Eventually.of_forall fun n => 𝒢.d_nonneg _ _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat K)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [𝒢.d_comm]; exact hbound n hn
  refine ⟨Z, fun t ht => ?_⟩
  rcases lt_trichotomy t 0 with hneg | rfl | hpos'
  ·
    obtain ⟨u, rfl⟩ : ∃ u, t = -u := ⟨-t, (neg_neg t).symm⟩
    have hu0 : 0 < u := by linarith
    have hlim := hpos u ⟨hu0, by linarith [ht.1]⟩
    have hXn : Tendsto (fun n : ℕ => X (u / n)) atTop (𝓝 1) := by
      have h0 := (X.continuous.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat u)
      rw [OneParam.map_zero] at h0
      exact h0
    have hconj : Tendsto (fun n : ℕ => ((X (u / n))⁻¹ * trotterSeq X Y n u * X (u / n))⁻¹)
        atTop (𝓝 ((1⁻¹ * Z u * 1)⁻¹)) := ((hXn.inv.mul hlim).mul hXn).inv
    rw [inv_one, one_mul, mul_one, ← OneParam.map_neg] at hconj
    exact hconj.congr fun n => (trotterSeq_neg X Y n u).symm
  · simp
  · exact hpos t ⟨hpos', ht.2⟩
include 𝒢 in
theorem exists_isTrotterSum [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (X Y : OneParam G) : ∃ Z, IsTrotterSum X Y Z := by
  have hC := 𝒢.C_pos
  obtain ⟨T₁, hT₁, L₁, hL₁, h₁⟩ := 𝒢.oneParam_lipschitz X
  obtain ⟨T₂, hT₂, L₂, hL₂, h₂⟩ := 𝒢.oneParam_lipschitz Y
  obtain ⟨r₀, hr₀, hK⟩ := 𝒢.exists_isCompact_le
  set L := max L₁ L₂ with hL_def
  have hL0 : 0 ≤ L := le_max_of_le_left hL₁
  set ε : ℝ := min (16 * 𝒢.C ^ 2)⁻¹ (r₀ / 2) with hε_def
  have hε : 0 < ε := lt_min (by positivity) (half_pos hr₀)
  set c : ℝ := min (min T₁ T₂) (ε / (L + 1)) with hc_def
  have hc : 0 < c := lt_min (lt_min hT₁ hT₂) (by positivity)
  have hLc : L * c ≤ ε := by
    calc L * c ≤ L * (ε / (L + 1)) := by gcongr; exact min_le_right _ _
      _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hlip : ∀ Z : OneParam G, ∀ T' L', 0 < T' → c ≤ T' → L' ≤ L →
      (∀ s, |s| ≤ T' → 𝒢.N (Z s) ≤ L' * |s|) →
      ∀ s, |s| ≤ 1 → 𝒢.N (OneParam.rescale c Z s) ≤ (L * c) * |s| := by
    intro Z T' L' _ hcT hL' hZ s hs
    have hcs : |c * s| ≤ T' := by
      rw [abs_mul, abs_of_pos hc]
      calc c * |s| ≤ c * 1 := by gcongr
        _ ≤ T' := by linarith
    rw [OneParam.rescale_apply]
    refine (hZ _ hcs).trans ?_
    rw [abs_mul, abs_of_pos hc]
    have := abs_nonneg s
    calc L' * (c * |s|) ≤ L * (c * |s|) := by gcongr
      _ = L * c * |s| := by ring
  have hX' := hlip X T₁ L₁ hT₁ ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _) h₁
  have hY' := hlip Y T₂ L₂ hT₂ ((min_le_left _ _).trans (min_le_right _ _)) (le_max_right _ _) h₂
  have h8 : 2 * (L * c) ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    have : ε ≤ (16 * 𝒢.C ^ 2)⁻¹ := min_le_left _ _
    have e : 2 * (16 * 𝒢.C ^ 2)⁻¹ = (8 * 𝒢.C ^ 2)⁻¹ := by field_simp; norm_num
    linarith
  have hr : 2 * (L * c) ≤ r₀ := by
    have : ε ≤ r₀ / 2 := min_le_right _ _
    linarith
  obtain ⟨Z', hZ'⟩ := 𝒢.exists_trotter_of_small (mul_nonneg hL0 hc.le) hX' hY' h8
    (𝒢.isCompact_setOf_le_of_le hK hr)
  refine ⟨OneParam.rescale c⁻¹ Z', c, hc, fun t ht => ?_⟩
  have htI : c⁻¹ * t ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le] at ht ⊢
    rw [abs_mul, abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc, mul_one]; exact ht
  have := hZ' _ htI
  simp only [trotterSeq_rescale, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this
  simpa using this
theorem d_trotterSeq_add_le [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) {n : ℕ} (hn : 1 ≤ n) :
    𝒢.d (trotterSeq X Y n t) (OneParam.add X Y t) ≤ 4 * 𝒢.C * L ^ 2 * t ^ 2 / n := by
  obtain ⟨T₀, hT₀, hW⟩ := isTrotterSum_add (𝒢.exists_isTrotterSum X Y)
  set W := OneParam.add X Y
  set K : ℝ := 4 * 𝒢.C * L ^ 2 * t ^ 2
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T₀)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hT₀.le) hk
  have hk1 : 1 ≤ k := by exact_mod_cast hk0
  have htk : t / k ∈ Set.Icc (-T₀) T₀ := by
    rw [Set.mem_Icc, ← abs_le, abs_div, Nat.abs_cast, div_le_iff₀ hk0]
    rw [div_lt_iff₀ hT₀] at hk; linarith
  have hsub : Tendsto (fun n' : ℕ => trotterSeq X Y (k * n') t) atTop (𝓝 (W t)) := by
    have := (hW _ htk).pow k
    rw [← OneParam.map_natCast_mul, mul_div_cancel₀ _ hk0.ne'] at this
    simpa only [trotterSeq_mul] using this
  have hR : Tendsto (fun n' : ℕ => K / n + K / ((k * n' : ℕ) : ℝ) +
      𝒢.d (trotterSeq X Y (k * n') t) (W t)) atTop (𝓝 (K / n + 0 + 𝒢.d (W t) (W t))) := by
    refine (tendsto_const_nhds.add ?_).add
      ((𝒢.continuous_d_left (W t)).continuousAt.tendsto.comp hsub)
    exact (tendsto_natCast_atTop_atTop.comp
      (tendsto_id.const_mul_atTop' (by omega : 0 < k))).const_div_atTop K
  rw [𝒢.d_self, add_zero, add_zero] at hR
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hR ?_
  filter_upwards [eventually_ge_atTop 1] with n' hn'
  have hkn : 1 ≤ k * n' := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hc := 𝒢.d_trotterSeq_le hL hX hY hLT ht hn hkn
  linarith [𝒢.d_triangle (trotterSeq X Y n t) (trotterSeq X Y (k * n') t) (W t)]
theorem tendsto_trotter [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) :
    Tendsto (fun n : ℕ => trotterSeq X Y n t) atTop (𝓝 (OneParam.add X Y t)) := by
  rw [𝒢.tendsto_nhds_iff]
  refine squeeze_zero' (Eventually.of_forall fun n => 𝒢.d_nonneg _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (4 * 𝒢.C * L ^ 2 * t ^ 2))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [𝒢.d_comm]; exact 𝒢.d_trotterSeq_add_le hL hX hY hLT ht hn
theorem d_mul_add_le_sq [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (hL : 0 ≤ L) (hX : ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|)
    (hY : ∀ s, |s| ≤ T → 𝒢.N (Y s) ≤ L * |s|) (hLT : L * T ≤ (8 * 𝒢.C ^ 2)⁻¹) {t : ℝ}
    (ht : |t| ≤ T) : 𝒢.d (X t * Y t) (OneParam.add X Y t) ≤ 4 * 𝒢.C * L ^ 2 * t ^ 2 := by
  have := 𝒢.d_trotterSeq_add_le hL hX hY hLT ht le_rfl
  simpa using this
theorem dist_mul_add_le [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] :
    ∃ δ > 0, ∃ A, ∀ X Y : OneParam G,
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, 𝒢.N (X t) ≤ δ ∧ 𝒢.N (Y t) ≤ δ) →
      𝒢.d (X 1 * Y 1) (OneParam.add X Y 1) ≤ A * 𝒢.N (X 1) * 𝒢.N (Y 1) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  refine ⟨(16 * 𝒢.C ^ 3)⁻¹, by positivity, 2 * 𝒢.C ^ 3, fun X Y hXY => ?_⟩
  set δ : ℝ := (16 * 𝒢.C ^ 3)⁻¹ with hδ_def
  have hδ2 : δ ≤ (2 * 𝒢.C ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  set L : ℝ := 2 * 𝒢.C * δ / 1 with hL_def
  have hLval : L = (8 * 𝒢.C ^ 2)⁻¹ := by rw [hL_def, hδ_def]; field_simp; ring
  have hL0 : 0 ≤ L := by rw [hLval]; positivity
  have hX := 𝒢.N_oneParam_le_of_le one_pos hδ2 fun t ht => (hXY t (abs_le.1 ht)).1
  have hY := 𝒢.N_oneParam_le_of_le one_pos hδ2 fun t ht => (hXY t (abs_le.1 ht)).2
  have hLT : L * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [mul_one, hLval]
  have hlim := 𝒢.tendsto_trotter hL0 hX hY hLT (t := 1) (by simp)
  have hR : Tendsto (fun n : ℕ => 𝒢.d (X 1 * Y 1) (trotterSeq X Y n 1)) atTop
      (𝓝 (𝒢.d (X 1 * Y 1) (OneParam.add X Y 1))) :=
    (𝒢.continuous_d_right _).continuousAt.tendsto.comp hlim
  refine le_of_tendsto hR ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1n : |(1 : ℝ) / n| ≤ 1 := by
    rw [abs_div, abs_one, Nat.abs_cast]; exact div_le_one_of_le₀ hn1 hn0.le
  have hsmall : ∀ Z : OneParam G, (∀ s, |s| ≤ 1 → 𝒢.N (Z s) ≤ L * |s|) →
      (n : ℝ) * 𝒢.N (Z (1 / n)) ≤ 𝒢.C⁻¹ := fun Z hZ => by
    have := hZ _ h1n
    rw [abs_div, abs_one, Nat.abs_cast] at this
    calc (n : ℝ) * 𝒢.N (Z (1 / n)) ≤ n * (L * (1 / n)) := by gcongr
      _ = L := by field_simp
      _ ≤ 𝒢.C⁻¹ := by rw [hLval]; exact 𝒢.inv8_le_inv
  have key := 𝒢.d_pow_mul_pow_le_pow (hsmall X hX) (hsmall Y hY)
  have e : ∀ Z : OneParam G, Z (1 / n) ^ n = Z 1 := fun Z => by
    rw [← OneParam.map_natCast_mul, mul_one_div_cancel hn0.ne']
  rw [e X, e Y] at key
  simpa [trotterSeq_def] using key
end GleasonNorm
def LieAlg (_𝒢 : GleasonNorm G) : Type _ := OneParam G
namespace LieAlg
variable {𝒢 : GleasonNorm G}
instance : FunLike (LieAlg 𝒢) ℝ G := inferInstanceAs (FunLike (OneParam G) ℝ G)
def ofOneParam (X : OneParam G) : LieAlg 𝒢 := X
def toOneParam (X : LieAlg 𝒢) : OneParam G := X
@[simp] theorem coe_toOneParam (X : LieAlg 𝒢) : ⇑(toOneParam X) = ⇑X := rfl
@[simp] theorem coe_ofOneParam (X : OneParam G) : ⇑(ofOneParam X : LieAlg 𝒢) = ⇑X := rfl
theorem ext {X Y : LieAlg 𝒢} (h : ∀ t, X t = Y t) : X = Y := DFunLike.ext _ _ h
theorem map_add (X : LieAlg 𝒢) (s t : ℝ) : X (s + t) = X s * X t := OneParam.map_add X s t
@[simp] theorem map_zero (X : LieAlg 𝒢) : X 0 = 1 := OneParam.map_zero X
theorem continuous (X : LieAlg 𝒢) : Continuous X := OneParam.continuous X
instance : Zero (LieAlg 𝒢) := ⟨ofOneParam OneParam.one⟩
instance : Neg (LieAlg 𝒢) := ⟨fun X => ofOneParam (OneParam.rescale (-1) (toOneParam X))⟩
instance : SMul ℝ (LieAlg 𝒢) := ⟨fun c X => ofOneParam (OneParam.rescale c (toOneParam X))⟩
instance : Add (LieAlg 𝒢) :=
  ⟨fun X Y => ofOneParam (OneParam.add (toOneParam X) (toOneParam Y))⟩
@[simp] theorem zero_apply (t : ℝ) : (0 : LieAlg 𝒢) t = 1 := rfl
@[simp] theorem neg_apply (X : LieAlg 𝒢) (t : ℝ) : (-X) t = X (-t) := by
  change X (-1 * t) = X (-t); rw [neg_one_mul]
@[simp] theorem smul_apply (c : ℝ) (X : LieAlg 𝒢) (t : ℝ) : (c • X) t = X (c * t) := rfl
theorem add_def (X Y : LieAlg 𝒢) :
    X + Y = ofOneParam (OneParam.add (toOneParam X) (toOneParam Y)) := rfl
theorem add_apply (X Y : LieAlg 𝒢) (t : ℝ) :
    (X + Y) t = OneParam.add (toOneParam X) (toOneParam Y) t := rfl
end LieAlg
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace OneParam
theorem tendsto_apply_div_nhds_one (X : OneParam G) (t : ℝ) :
    Tendsto (fun n : ℕ => X (t / n)) atTop (𝓝 1) := by
  have h0 := (X.continuous.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat t)
  rw [OneParam.map_zero] at h0
  exact h0
theorem pow_apply_div (X : OneParam G) {n : ℕ} (hn : n ≠ 0) (t : ℝ) : X (t / n) ^ n = X t := by
  rw [← map_natCast_mul, mul_div_cancel₀ _ (by exact_mod_cast hn)]
theorem isTrotterSum_of_eventually {X Y Z : OneParam G}
    (h : ∀ t, ∀ n : ℕ, n ≠ 0 → trotterSeq X Y n t = Z t) : IsTrotterSum X Y Z :=
  ⟨1, one_pos, fun t _ => tendsto_const_nhds.congr'
    ((eventually_ne_atTop 0).mono fun n hn => (h t n hn).symm)⟩
theorem isTrotterSum_one_left (X : OneParam G) : IsTrotterSum one X X :=
  isTrotterSum_of_eventually fun t n hn => by
    rw [trotterSeq_def, one_apply, one_mul, pow_apply_div X hn]
theorem isTrotterSum_one_right (X : OneParam G) : IsTrotterSum X one X :=
  isTrotterSum_of_eventually fun t n hn => by
    rw [trotterSeq_def, one_apply, mul_one, pow_apply_div X hn]
theorem isTrotterSum_neg_left (X : OneParam G) : IsTrotterSum (rescale (-1) X) X one :=
  isTrotterSum_of_eventually fun t n _ => by
    rw [trotterSeq_def, rescale_apply, neg_one_mul, OneParam.map_neg, inv_mul_cancel, one_pow,
      one_apply]
theorem isTrotterSum_rescale_add (X : OneParam G) (a b : ℝ) :
    IsTrotterSum (rescale a X) (rescale b X) (rescale (a + b) X) :=
  isTrotterSum_of_eventually fun t n hn => by
    rw [trotterSeq_def, rescale_apply, rescale_apply, ← OneParam.map_add, ← add_mul,
      rescale_apply, mul_div_assoc', pow_apply_div X hn]
theorem rescale_zero (X : OneParam G) : rescale 0 X = one := by
  apply HSFormal.GY.OneParam.ext
  intro t
  simp
theorem rescale_one (X : OneParam G) : rescale 1 X = X := by
  apply HSFormal.GY.OneParam.ext
  intro t
  simp
theorem rescale_rescale (a b : ℝ) (X : OneParam G) :
    rescale a (rescale b X) = rescale (b * a) X := by
  apply HSFormal.GY.OneParam.ext
  intro t
  simp [mul_assoc]
theorem trotterSeq_swap (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq Y X n t = (X (t / n))⁻¹ * trotterSeq X Y n t * X (t / n) := by
  rw [trotterSeq_def, trotterSeq_def]
  have h := conj_pow (a := (X (t / n))⁻¹) (b := X (t / n) * Y (t / n)) (i := n)
  rw [inv_inv] at h
  rw [← h]
  congr 1
  group
theorem IsTrotterSum.swap [IsTopologicalGroup G] {X Y Z : OneParam G} (h : IsTrotterSum X Y Z) :
    IsTrotterSum Y X Z := by
  obtain ⟨T, hT, hZ⟩ := h
  refine ⟨T, hT, fun t ht => ?_⟩
  have hX := X.tendsto_apply_div_nhds_one t
  have := ((hX.inv.mul (hZ t ht)).mul hX)
  rw [inv_one, one_mul, mul_one] at this
  exact this.congr fun n => (trotterSeq_swap X Y n t).symm
theorem trotterSeq_conj [ContinuousMul G] (g : G) (X Y : OneParam G) (n : ℕ) (t : ℝ) :
    trotterSeq (conj g X) (conj g Y) n t = g * trotterSeq X Y n t * g⁻¹ := by
  rw [trotterSeq_def, trotterSeq_def, conj_apply, conj_apply, ← conj_pow]
  congr 1
  group
theorem IsTrotterSum.conj [IsTopologicalGroup G] {X Y Z : OneParam G} (h : IsTrotterSum X Y Z)
    (g : G) : IsTrotterSum (conj g X) (conj g Y) (conj g Z) := by
  obtain ⟨T, hT, hZ⟩ := h
  refine ⟨T, hT, fun t ht => ?_⟩
  have := (tendsto_const_nhds (x := g)).mul (hZ t ht) |>.mul (tendsto_const_nhds (x := g⁻¹))
  exact this.congr fun n => (trotterSeq_conj g X Y n t).symm
variable [T2Space G]
theorem one_add (X : OneParam G) : add one X = X :=
  add_eq_of_isTrotterSum (isTrotterSum_one_left X)
theorem add_one (X : OneParam G) : add X one = X :=
  add_eq_of_isTrotterSum (isTrotterSum_one_right X)
theorem neg_add_cancel (X : OneParam G) : add (rescale (-1) X) X = one :=
  add_eq_of_isTrotterSum (isTrotterSum_neg_left X)
theorem rescale_add_rescale (X : OneParam G) (a b : ℝ) :
    add (rescale a X) (rescale b X) = rescale (a + b) X :=
  add_eq_of_isTrotterSum (isTrotterSum_rescale_add X a b)
theorem add_comm_of_exists [IsTopologicalGroup G] {X Y : OneParam G}
    (h : ∃ Z, IsTrotterSum X Y Z) : add Y X = add X Y :=
  add_eq_of_isTrotterSum (isTrotterSum_add h).swap
theorem rescale_add_of_exists {X Y : OneParam G} (h : ∃ Z, IsTrotterSum X Y Z) (c : ℝ) :
    add (rescale c X) (rescale c Y) = rescale c (add X Y) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [rescale_zero, rescale_zero, rescale_zero, one_add]
  · exact add_eq_of_isTrotterSum ((isTrotterSum_add h).rescale hc)
theorem conj_add_of_exists [IsTopologicalGroup G] {X Y : OneParam G}
    (h : ∃ Z, IsTrotterSum X Y Z) (g : G) : add (conj g X) (conj g Y) = conj g (add X Y) :=
  add_eq_of_isTrotterSum ((isTrotterSum_add h).conj g)
end OneParam
namespace GleasonNorm
open OneParam
variable {𝒢 : GleasonNorm G}
def IsLip (𝒢 : GleasonNorm G) (X : OneParam G) (T L : ℝ) : Prop :=
  ∀ s, |s| ≤ T → 𝒢.N (X s) ≤ L * |s|
theorem IsLip.mono {X : OneParam G} {T L T' L' : ℝ} (h : 𝒢.IsLip X T L) (hT : T' ≤ T)
    (hL : L ≤ L') : 𝒢.IsLip X T' L' := fun s hs =>
  (h s (hs.trans hT)).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg s))
theorem exists_isLip_list (𝒢 : GleasonNorm G) (l : List (OneParam G)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T > 0, ∃ L ≥ 0, L * T ≤ ε ∧ ∀ X ∈ l, 𝒢.IsLip X T L := by
  induction l with
  | nil => exact ⟨1, one_pos, 0, le_rfl, by simp [hε.le], by simp⟩
  | cons X l ih =>
    obtain ⟨T₁, hT₁, L₁, hL₁, h₁⟩ := 𝒢.oneParam_lipschitz X
    obtain ⟨T₂, hT₂, L₂, hL₂, -, h₂⟩ := ih
    set L := max L₁ L₂
    have hL : 0 ≤ L := le_max_of_le_left hL₁
    refine ⟨min (min T₁ T₂) (ε / (L + 1)), lt_min (lt_min hT₁ hT₂) (by positivity), L, hL, ?_, ?_⟩
    · calc L * min (min T₁ T₂) (ε / (L + 1)) ≤ L * (ε / (L + 1)) := by
            gcongr; exact min_le_right _ _
        _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    · intro Y hY
      rcases List.mem_cons.1 hY with rfl | hY
      · exact IsLip.mono h₁ ((min_le_left _ _).trans (min_le_left _ _)) (le_max_left _ _)
      · exact (h₂ Y hY).mono ((min_le_left _ _).trans (min_le_right _ _)) (le_max_right _ _)
private theorem tendsto_zero_of_le_div {f : ℕ → ℝ} (K : ℝ) (h0 : ∀ n, 0 ≤ f n)
    (h : ∀ n : ℕ, 1 ≤ n → f n ≤ K / n) : Tendsto f atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall h0) ((eventually_ge_atTop 1).mono h)
    (tendsto_const_div_atTop_nhds_zero_nat K)
private theorem small_facts (𝒢 : GleasonNorm G) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ (16 * 𝒢.C ^ 2)⁻¹) :
    x ≤ 𝒢.C⁻¹ ∧ 4 * 𝒢.C * x ^ 2 ≤ 𝒢.C⁻¹ ∧ 3 * x ≤ (4 * 𝒢.C ^ 2)⁻¹ ∧
      x ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  have hCx : 𝒢.C * x ≤ 1 / 16 := by
    have : 𝒢.C * x ≤ 𝒢.C * (16 * 𝒢.C ^ 2)⁻¹ := by gcongr
    have e : 𝒢.C * (16 * 𝒢.C ^ 2)⁻¹ = (16 * 𝒢.C)⁻¹ := by field_simp
    rw [e] at this
    exact this.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith))
  have h16 : (16 * 𝒢.C ^ 2)⁻¹ ≤ 𝒢.C⁻¹ := inv_anti₀ hC (by nlinarith)
  have h1 : x ≤ 𝒢.C⁻¹ := hx.trans h16
  refine ⟨h1, ?_, ?_, hx.trans (inv_anti₀ (by positivity) (by nlinarith))⟩
  · calc 4 * 𝒢.C * x ^ 2 = 4 * (𝒢.C * x) * x := by ring
      _ ≤ 4 * (1 / 16) * x := by gcongr
      _ ≤ 𝒢.C⁻¹ := by linarith
  · have e : 3 * (16 * 𝒢.C ^ 2)⁻¹ = 3 / 4 * (4 * 𝒢.C ^ 2)⁻¹ := by field_simp; ring
    have : 0 ≤ (4 * 𝒢.C ^ 2)⁻¹ := by positivity
    linarith
theorem add_assoc' [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] (𝒢 : GleasonNorm G)
    (X Y Z : OneParam G) : add (add X Y) Z = add X (add Y Z) := by
  have hC := 𝒢.C_pos
  set W := add X Y with hW_def
  set V := add Y Z with hV_def
  obtain ⟨T, hT, L, hL, hLT, hlip⟩ :=
    𝒢.exists_isLip_list [X, Y, Z, W, V] (ε := (16 * 𝒢.C ^ 2)⁻¹) (by positivity)
  have hX : 𝒢.IsLip X T L := hlip X (by simp)
  have hY : 𝒢.IsLip Y T L := hlip Y (by simp)
  have hZ : 𝒢.IsLip Z T L := hlip Z (by simp)
  have hW : 𝒢.IsLip W T L := hlip W (by simp)
  have hV : 𝒢.IsLip V T L := hlip V (by simp)
  obtain ⟨-, -, hL3, hL8⟩ := small_facts 𝒢 (mul_nonneg hL hT.le) hLT
  have key : ∀ t, |t| ≤ T → ∀ n : ℕ, 1 ≤ n →
      𝒢.d (trotterSeq W Z n t) ((X (t / n) * Y (t / n) * Z (t / n)) ^ n) ≤
        16 * 𝒢.C * L ^ 2 * t ^ 2 / n ∧
      𝒢.d (trotterSeq X V n t) ((X (t / n) * Y (t / n) * Z (t / n)) ^ n) ≤
        8 * 𝒢.C * L ^ 2 * t ^ 2 / n := by
    intro t ht n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set s := t / n with hs_def
    have hs_abs : |s| = |t| / n := by rw [hs_def, abs_div, Nat.abs_cast]
    have hsT : |s| ≤ T := by rw [hs_abs]; exact (div_le_self (abs_nonneg t) hn1).trans ht
    have hLs : L * |s| ≤ (16 * 𝒢.C ^ 2)⁻¹ := le_trans (by gcongr) hLT
    obtain ⟨hLsC, hLs2, -, -⟩ := small_facts 𝒢 (mul_nonneg hL (abs_nonneg s)) hLs
    have nX := hX s hsT
    have nY := hY s hsT
    have nZ := hZ s hsT
    have nW := hW s hsT
    have nV := hV s hsT
    have hnLs : (n : ℝ) * (L * |s|) = L * |t| := by rw [hs_abs]; field_simp
    have hLt : L * |t| ≤ L * T := by gcongr
    have hsq : 4 * 𝒢.C * L ^ 2 * s ^ 2 = 4 * 𝒢.C * (L * |s|) ^ 2 := by rw [mul_pow, sq_abs]; ring
    have p22W : 𝒢.d (X s * Y s) (W s) ≤ 4 * 𝒢.C * L ^ 2 * s ^ 2 :=
      𝒢.d_mul_add_le_sq hL hX hY hL8 hsT
    have p22V : 𝒢.d (Y s * Z s) (V s) ≤ 4 * 𝒢.C * L ^ 2 * s ^ 2 :=
      𝒢.d_mul_add_le_sq hL hY hZ hL8 hsT
    have hd1 : 𝒢.d (W s * Z s) (X s * Y s * Z s) ≤ 2 * (4 * 𝒢.C * L ^ 2 * s ^ 2) := by
      have hWXY : 𝒢.d (W s) (X s * Y s) ≤ 𝒢.C⁻¹ := by
        rw [𝒢.d_comm]; exact p22W.trans (hsq ▸ hLs2)
      have h1 := 𝒢.d_mul_right_le hWXY (nZ.trans hLsC)
      have hCZ : 1 + 𝒢.C * 𝒢.N (Z s) ≤ 2 := by
        have : 𝒢.C * 𝒢.N (Z s) ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr; exact nZ.trans hLsC
        rw [mul_inv_cancel₀ hC.ne'] at this; linarith
      have h0 := 𝒢.d_nonneg (X s * Y s) (W s)
      calc 𝒢.d (W s * Z s) (X s * Y s * Z s)
          ≤ (1 + 𝒢.C * 𝒢.N (Z s)) * 𝒢.d (W s) (X s * Y s) := h1
        _ ≤ 2 * (4 * 𝒢.C * L ^ 2 * s ^ 2) := by
            rw [𝒢.d_comm (W s)]; gcongr
    have hd2 : 𝒢.d (X s * V s) (X s * Y s * Z s) ≤ 4 * 𝒢.C * L ^ 2 * s ^ 2 := by
      rw [mul_assoc (X s), 𝒢.d_mul_left, 𝒢.d_comm]; exact p22V
    have hNb : (n : ℝ) * 𝒢.N (X s * Y s * Z s) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      have := 𝒢.mul_le (X s * Y s) (Z s)
      have := 𝒢.mul_le (X s) (Y s)
      calc (n : ℝ) * 𝒢.N (X s * Y s * Z s) ≤ n * (3 * (L * |s|)) := by gcongr; linarith
        _ = 3 * (L * |t|) := by rw [← hnLs]; ring
        _ ≤ 3 * (L * T) := by gcongr
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hL3
    have hNa : ∀ A : OneParam G, 𝒢.N (A s) ≤ L * |s| → ∀ B : OneParam G,
        𝒢.N (B s) ≤ L * |s| → (n : ℝ) * 𝒢.N (A s * B s) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      intro A hA B hB
      have := 𝒢.mul_le (A s) (B s)
      have h3 : 0 ≤ L * |t| := mul_nonneg hL (abs_nonneg t)
      calc (n : ℝ) * 𝒢.N (A s * B s) ≤ n * (2 * (L * |s|)) := by gcongr; linarith
        _ = 2 * (L * |t|) := by rw [← hnLs]; ring
        _ ≤ 3 * (L * T) := by linarith
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hL3
    have hp1 := 𝒢.d_pow_le_mul_d (hNa W nW Z nZ) hNb
    have hp2 := 𝒢.d_pow_le_mul_d (hNa X nX V nV) hNb
    have hs2 : (n : ℝ) * s ^ 2 = t ^ 2 / n := by rw [hs_def]; field_simp
    constructor
    · rw [trotterSeq_def]
      calc 𝒢.d ((W s * Z s) ^ n) ((X s * Y s * Z s) ^ n)
          ≤ 2 * n * 𝒢.d (W s * Z s) (X s * Y s * Z s) := hp1
        _ ≤ 2 * n * (2 * (4 * 𝒢.C * L ^ 2 * s ^ 2)) := by gcongr
        _ = 16 * 𝒢.C * L ^ 2 * (n * s ^ 2) := by ring
        _ = 16 * 𝒢.C * L ^ 2 * t ^ 2 / n := by rw [hs2]; ring
    · rw [trotterSeq_def]
      calc 𝒢.d ((X s * V s) ^ n) ((X s * Y s * Z s) ^ n)
          ≤ 2 * n * 𝒢.d (X s * V s) (X s * Y s * Z s) := hp2
        _ ≤ 2 * n * (4 * 𝒢.C * L ^ 2 * s ^ 2) := by gcongr
        _ = 8 * 𝒢.C * L ^ 2 * (n * s ^ 2) := by ring
        _ = 8 * 𝒢.C * L ^ 2 * t ^ 2 / n := by rw [hs2]; ring
  obtain ⟨TS, hTS, hS⟩ := isTrotterSum_add (𝒢.exists_isTrotterSum W Z)
  symm
  refine add_eq_of_isTrotterSum ⟨min T TS, lt_min hT hTS, fun t ht => ?_⟩
  have htT : |t| ≤ T := abs_le.2 ⟨le_trans (neg_le_neg (min_le_left _ _)) ht.1,
    ht.2.trans (min_le_left _ _)⟩
  have htS : t ∈ Set.Icc (-TS) TS :=
    ⟨le_trans (neg_le_neg (min_le_right _ _)) ht.1, ht.2.trans (min_le_right _ _)⟩
  have h1 : Tendsto (fun n : ℕ => (X (t / n) * Y (t / n) * Z (t / n)) ^ n) atTop
      (𝓝 (add W Z t)) :=
    𝒢.tendsto_of_tendsto_d (hS t htS) (tendsto_zero_of_le_div _ (fun n => 𝒢.d_nonneg _ _)
      fun n hn => (key t htT n hn).1)
  exact 𝒢.tendsto_of_tendsto_d h1 (tendsto_zero_of_le_div _ (fun n => 𝒢.d_nonneg _ _)
    fun n hn => by rw [𝒢.d_comm]; exact (key t htT n hn).2)
end GleasonNorm
namespace LieAlg
open OneParam
section Basic
variable {𝒢 : GleasonNorm G}
@[simp] theorem map_neg (X : LieAlg 𝒢) (t : ℝ) : X (-t) = (X t)⁻¹ := OneParam.map_neg X t
theorem map_sub (X : LieAlg 𝒢) (s t : ℝ) : X (s - t) = X s * (X t)⁻¹ := OneParam.map_sub X s t
theorem map_natCast_mul (X : LieAlg 𝒢) (n : ℕ) (t : ℝ) : X (n * t) = X t ^ n :=
  OneParam.map_natCast_mul X n t
theorem map_intCast_mul (X : LieAlg 𝒢) (n : ℤ) (t : ℝ) : X (n * t) = X t ^ n :=
  OneParam.map_intCast_mul X n t
theorem commute (X : LieAlg 𝒢) (s t : ℝ) : Commute (X s) (X t) := OneParam.commute X s t
@[simp] theorem toOneParam_apply (X : LieAlg 𝒢) (t : ℝ) : toOneParam X t = X t := rfl
end Basic
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {𝒢 : GleasonNorm G}
theorem isTrotterSum_add (X Y : LieAlg 𝒢) :
    IsTrotterSum (toOneParam X) (toOneParam Y) (toOneParam (X + Y)) :=
  OneParam.isTrotterSum_add (𝒢.exists_isTrotterSum _ _)
instance : AddCommGroup (LieAlg 𝒢) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  add_assoc X Y Z := 𝒢.add_assoc' (toOneParam X) (toOneParam Y) (toOneParam Z)
  zero_add X := OneParam.one_add (toOneParam X)
  add_zero X := OneParam.add_one (toOneParam X)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := OneParam.neg_add_cancel (toOneParam X)
  add_comm X Y := OneParam.add_comm_of_exists (𝒢.exists_isTrotterSum (toOneParam Y) (toOneParam X))
instance : Module ℝ (LieAlg 𝒢) where
  smul := (· • ·)
  one_smul X := LieAlg.ext fun t => by simp
  mul_smul a b X := LieAlg.ext fun t => by simp only [smul_apply]; ring_nf
  smul_zero c := LieAlg.ext fun t => by simp
  smul_add c X Y :=
    (OneParam.rescale_add_of_exists (𝒢.exists_isTrotterSum (toOneParam X) (toOneParam Y)) c).symm
  add_smul a b X := (OneParam.rescale_add_rescale (toOneParam X) a b).symm
  zero_smul X := LieAlg.ext fun t => by simp
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem natCast_smul_apply (n : ℕ) (X : LieAlg 𝒢) (t : ℝ) : ((n : ℝ) • X) t = X t ^ n := by
  rw [smul_apply]; exact OneParam.map_natCast_mul (toOneParam X) n t
def conj (g : G) : LieAlg 𝒢 →ₗ[ℝ] LieAlg 𝒢 where
  toFun X := ofOneParam (OneParam.conj g (toOneParam X))
  map_add' X Y :=
    (OneParam.conj_add_of_exists (𝒢.exists_isTrotterSum (toOneParam X) (toOneParam Y)) g).symm
  map_smul' _ _ := LieAlg.ext fun _ => rfl
@[simp] theorem conj_apply (g : G) (X : LieAlg 𝒢) (t : ℝ) : conj g X t = g * X t * g⁻¹ := rfl
end LieAlg
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace WeakGleasonNorm
variable (𝒩 : WeakGleasonNorm G)
theorem N_le_of_isLip {X : OneParam G} {T L : ℝ} (hT : 0 < T)
    (hX : ∀ s, |s| ≤ T → 𝒩.N (X s) ≤ L * |s|) (t : ℝ) : 𝒩.N (X t) ≤ L * |t| := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|t| / T)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hT.le) hk
  have hs : |t / k| ≤ T := by
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hk0]
    rw [div_lt_iff₀ hT] at hk; linarith
  have e : X t = X (t / k) ^ k := by rw [← OneParam.map_natCast_mul, mul_div_cancel₀ _ hk0.ne']
  rw [e]
  calc 𝒩.N (X (t / k) ^ k) ≤ k * 𝒩.N (X (t / k)) := 𝒩.N_pow_le _ _
    _ ≤ k * (L * |t / k|) := by gcongr; exact hX _ hs
    _ = L * |t| := by rw [abs_div, Nat.abs_cast]; field_simp
theorem exists_N_le_mul_abs (X : OneParam G) : ∃ L ≥ 0, ∀ t, 𝒩.N (X t) ≤ L * |t| := by
  obtain ⟨T, hT, L, hL, h⟩ := 𝒩.oneParam_lipschitz X
  exact ⟨L, hL, 𝒩.N_le_of_isLip hT h⟩
def oneParamNorm (X : OneParam G) : ℝ := ⨆ t : Set.Ioi (0 : ℝ), 𝒩.N (X t) / t
instance : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
theorem bddAbove_oneParamNorm (X : OneParam G) :
    BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) => 𝒩.N (X t) / t) := by
  obtain ⟨L, -, h⟩ := 𝒩.exists_N_le_mul_abs X
  refine ⟨L, ?_⟩
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  have h1 := h t
  have ht' : (0 : ℝ) < t := ht
  rw [abs_of_pos ht'] at h1
  show 𝒩.N (X t) / t ≤ L
  rwa [div_le_iff₀ ht']
theorem N_le_oneParamNorm_mul (X : OneParam G) (t : ℝ) :
    𝒩.N (X t) ≤ 𝒩.oneParamNorm X * |t| := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have h' : (0 : ℝ) < -t := neg_pos.2 h
    have := le_ciSup (𝒩.bddAbove_oneParamNorm X) ⟨-t, h'⟩
    simp only at this
    rw [div_le_iff₀ h', OneParam.map_neg, 𝒩.N_inv] at this
    rwa [abs_of_neg h]
  · simp
  · have := le_ciSup (𝒩.bddAbove_oneParamNorm X) ⟨t, h⟩
    simp only at this
    rw [div_le_iff₀ h] at this
    rwa [abs_of_pos h]
theorem oneParamNorm_le {X : OneParam G} {L : ℝ} (h : ∀ t, 0 < t → 𝒩.N (X t) ≤ L * t) :
    𝒩.oneParamNorm X ≤ L :=
  ciSup_le fun ⟨t, ht⟩ => by
    have ht' : (0 : ℝ) < t := ht
    show 𝒩.N (X t) / t ≤ L
    rw [div_le_iff₀ ht']; exact h t ht'
theorem oneParamNorm_nonneg (X : OneParam G) : 0 ≤ 𝒩.oneParamNorm X :=
  le_trans (by simpa using 𝒩.nonneg (X 1))
    (le_ciSup (𝒩.bddAbove_oneParamNorm X) ⟨1, Set.mem_Ioi.2 one_pos⟩)
end WeakGleasonNorm
namespace LieAlg
open OneParam
variable {𝒢 : GleasonNorm G}
instance : Norm (LieAlg 𝒢) := ⟨fun X => 𝒢.oneParamNorm (toOneParam X)⟩
theorem norm_def (X : LieAlg 𝒢) : ‖X‖ = 𝒢.oneParamNorm (toOneParam X) := rfl
theorem N_apply_le (X : LieAlg 𝒢) (t : ℝ) : 𝒢.N (X t) ≤ ‖X‖ * |t| :=
  𝒢.N_le_oneParamNorm_mul (toOneParam X) t
theorem norm_le_of_forall {X : LieAlg 𝒢} {L : ℝ} (h : ∀ t, 0 < t → 𝒢.N (X t) ≤ L * t) :
    ‖X‖ ≤ L :=
  𝒢.oneParamNorm_le h
theorem norm_le_of_forall_abs {X : LieAlg 𝒢} {L : ℝ} (h : ∀ t, 𝒢.N (X t) ≤ L * |t|) : ‖X‖ ≤ L :=
  norm_le_of_forall fun t ht => by simpa [abs_of_pos ht] using h t
theorem norm_nonneg' (X : LieAlg 𝒢) : 0 ≤ ‖X‖ := 𝒢.oneParamNorm_nonneg (toOneParam X)
theorem norm_zero' : ‖(0 : LieAlg 𝒢)‖ = 0 :=
  le_antisymm (norm_le_of_forall fun t _ => by simp) (norm_nonneg' _)
theorem norm_smul_le' (c : ℝ) (X : LieAlg 𝒢) : ‖c • X‖ ≤ |c| * ‖X‖ :=
  norm_le_of_forall fun t ht => by
    rw [smul_apply]
    refine (N_apply_le X (c * t)).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos ht]; ring
theorem norm_smul' (c : ℝ) (X : LieAlg 𝒢) : ‖c • X‖ = |c| * ‖X‖ := by
  refine le_antisymm (norm_smul_le' c X) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp [norm_nonneg']
  have e : c⁻¹ • c • X = X := LieAlg.ext fun t => by
    rw [smul_apply, smul_apply, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have h := norm_smul_le' c⁻¹ (c • X)
  rw [e, abs_inv] at h
  have hc' : 0 < |c| := abs_pos.2 hc
  rw [inv_mul_eq_div, le_div_iff₀ hc'] at h
  linarith
theorem eq_zero_of_norm_eq_zero {X : LieAlg 𝒢} (h : ‖X‖ = 0) : X = 0 :=
  LieAlg.ext fun t => by
    have := N_apply_le X t
    rw [h, zero_mul] at this
    rw [zero_apply]
    exact 𝒢.eq_one _ (le_antisymm this (𝒢.nonneg _))
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
theorem N_add_apply_le (X Y : LieAlg 𝒢) (t : ℝ) : 𝒢.N ((X + Y) t) ≤ (‖X‖ + ‖Y‖) * |t| := by
  obtain ⟨T, hT, hS⟩ := isTrotterSum_add X Y
  refine 𝒢.N_le_of_isLip hT (fun s hs => ?_) t
  have hlim := hS s (abs_le.1 hs)
  refine le_of_tendsto ((𝒢.continuous.tendsto _).comp hlim) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  show 𝒢.N (trotterSeq (toOneParam X) (toOneParam Y) n s) ≤ (‖X‖ + ‖Y‖) * |s|
  rw [trotterSeq_def]
  have h1 := 𝒢.N_pow_le (X (s / n) * Y (s / n)) n
  have h2 := 𝒢.mul_le (X (s / n)) (Y (s / n))
  have h3 := N_apply_le X (s / n)
  have h4 := N_apply_le Y (s / n)
  rw [abs_div, Nat.abs_cast] at h3 h4
  calc 𝒢.N ((X (s / n) * Y (s / n)) ^ n) ≤ n * (‖X‖ * (|s| / n) + ‖Y‖ * (|s| / n)) := by
        refine h1.trans ?_; gcongr; linarith
    _ = (‖X‖ + ‖Y‖) * |s| := by field_simp
theorem norm_add_le' (X Y : LieAlg 𝒢) : ‖X + Y‖ ≤ ‖X‖ + ‖Y‖ :=
  norm_le_of_forall_abs (N_add_apply_le X Y)
theorem normedSpaceCore : NormedSpace.Core ℝ (LieAlg 𝒢) where
  norm_nonneg := norm_nonneg'
  norm_smul c X := by rw [norm_smul', Real.norm_eq_abs]
  norm_triangle := norm_add_le'
  norm_eq_zero_iff X := ⟨eq_zero_of_norm_eq_zero, fun h => h ▸ norm_zero'⟩
instance : NormedAddCommGroup (LieAlg 𝒢) := NormedAddCommGroup.ofCore normedSpaceCore
instance : NormedSpace ℝ (LieAlg 𝒢) := NormedSpace.ofCore normedSpaceCore
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
@[simp] theorem norm_neg_apply_le (X : LieAlg 𝒢) (t : ℝ) : 𝒢.N ((-X) t) ≤ ‖X‖ * |t| := by
  rw [neg_apply, map_neg, 𝒢.N_inv]; exact N_apply_le X t
theorem norm_sub_le_d {X Y : LieAlg 𝒢} (hX : ‖X‖ ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hY : ‖Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹) : ‖X - Y‖ ≤ 4 * 𝒢.C * 𝒢.d (X 1) (Y 1) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  set r₀ : ℝ := (8 * 𝒢.C ^ 2)⁻¹ with hr₀_def
  set D := 𝒢.d (X 1) (Y 1) with hD_def
  have hD : 0 ≤ D := 𝒢.d_nonneg _ _
  have hr0 : 0 ≤ r₀ := by positivity
  have hr4 : r₀ ≤ (4 * 𝒢.C ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have hrC : 2 * r₀ ≤ 𝒢.C⁻¹ := by
    have e : 2 * r₀ = (4 * 𝒢.C ^ 2)⁻¹ := by rw [hr₀_def]; field_simp; norm_num
    rw [e]; exact inv_anti₀ hC (by nlinarith)
  have lipX : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam X s) ≤ r₀ * |s| := fun s _ =>
    (N_apply_le X s).trans (by gcongr)
  have lipY' : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam (-Y) s) ≤ r₀ * |s| := fun s _ =>
    (norm_neg_apply_le Y s).trans (by gcongr)
  have hr8 : r₀ * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [mul_one]
  have step : ∀ m : ℕ, 1 ≤ m → 𝒢.N ((X - Y) (1 / m)) ≤ 4 * 𝒢.C * D / m := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1m : |(1 : ℝ) / m| ≤ 1 := by
      rw [abs_div, abs_one, Nat.abs_cast]; exact div_le_one_of_le₀ hm1 hm0.le
    have hlim := 𝒢.tendsto_trotter hr0 lipX lipY' hr8 h1m
    have e : OneParam.add (toOneParam X) (toOneParam (-Y)) (1 / m) = (X - Y) (1 / m) := by
      rw [sub_eq_add_neg]; rfl
    rw [e] at hlim
    refine le_of_tendsto ((𝒢.continuous.tendsto _).comp hlim) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hmn0 : (0 : ℝ) < m * n := by positivity
    have hs : (1 : ℝ) / m / n = 1 / (m * n) := by rw [div_div]
    set g := X (1 / (m * n)) with hg_def
    set h := Y (1 / (m * n)) with hh_def
    have eg : toOneParam X ((1 : ℝ) / m / n) = g := by rw [hs]; rfl
    have eh : toOneParam (-Y) ((1 : ℝ) / m / n) = h⁻¹ := by
      show (-Y) _ = _; rw [neg_apply, map_neg, hs]
    show 𝒢.N (trotterSeq (toOneParam X) (toOneParam (-Y)) n (1 / m)) ≤ 4 * 𝒢.C * D / m
    rw [trotterSeq_def, eg, eh]
    have habs : |(1 : ℝ) / (m * n)| = 1 / (m * n) := abs_of_pos (by positivity)
    have hNg : 𝒢.N g ≤ r₀ * (1 / (m * n)) := by
      have := N_apply_le X (1 / (m * n)); rw [habs] at this; exact this.trans (by gcongr)
    have hNh : 𝒢.N h ≤ r₀ * (1 / (m * n)) := by
      have := N_apply_le Y (1 / (m * n)); rw [habs] at this; exact this.trans (by gcongr)
    have hsmall : r₀ * (1 / (m * n)) ≤ r₀ := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [mul_one_div]; exact div_le_self hr0 (one_le_mul_of_one_le_of_one_le hm1 hn1)
    have hconj : 𝒢.N (g * h⁻¹) ≤ 2 * 𝒢.d g h := by
      have e1 : g * h⁻¹ = h * (h⁻¹ * g) * h⁻¹ := by group
      have hNhC : 𝒢.N h ≤ 𝒢.C⁻¹ := by linarith
      have hdhg : 𝒢.N (h⁻¹ * g) ≤ 𝒢.C⁻¹ := by
        have := 𝒢.mul_le h⁻¹ g; rw [𝒢.N_inv] at this; linarith
      have := 𝒢.N_conj_le hdhg hNhC
      rw [← e1] at this
      have hCh : 1 + 𝒢.C * 𝒢.N h ≤ 2 := by
        have : 𝒢.C * 𝒢.N h ≤ 𝒢.C * 𝒢.C⁻¹ := by gcongr
        rw [mul_inv_cancel₀ hC.ne'] at this; linarith
      have hdd : 𝒢.N (h⁻¹ * g) = 𝒢.d g h := by rw [𝒢.d_comm]; rfl
      calc 𝒢.N (g * h⁻¹) ≤ (1 + 𝒢.C * 𝒢.N h) * 𝒢.N (h⁻¹ * g) := this
        _ ≤ 2 * 𝒢.N (h⁻¹ * g) := by gcongr; exact 𝒢.nonneg _
        _ = 2 * 𝒢.d g h := by rw [hdd]
    have hgmn : ((m * n : ℕ) : ℝ) * 𝒢.N g ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      push_cast
      calc (m : ℝ) * n * 𝒢.N g ≤ m * n * (r₀ * (1 / (m * n))) := by gcongr
        _ = r₀ := by field_simp
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hr4
    have hhmn : ((m * n : ℕ) : ℝ) * 𝒢.N h ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
      push_cast
      calc (m : ℝ) * n * 𝒢.N h ≤ m * n * (r₀ * (1 / (m * n))) := by gcongr
        _ = r₀ := by field_simp
        _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hr4
    have h16 := 𝒢.mul_d_le_d_pow hgmn hhmn
    have egp : g ^ (m * n) = X 1 := by
      rw [hg_def, ← map_natCast_mul]; congr 1; push_cast; field_simp
    have ehp : h ^ (m * n) = Y 1 := by
      rw [hh_def, ← map_natCast_mul]; congr 1; push_cast; field_simp
    rw [egp, ehp] at h16
    push_cast at h16
    have hdgh : 𝒢.d g h ≤ 2 * 𝒢.C * D / (m * n) := by rw [le_div_iff₀ hmn0]; linarith
    calc 𝒢.N ((g * h⁻¹) ^ n) ≤ n * 𝒢.N (g * h⁻¹) := 𝒢.N_pow_le _ _
      _ ≤ n * (2 * (2 * 𝒢.C * D / (m * n))) := by gcongr; linarith
      _ = 4 * 𝒢.C * D / m := by field_simp; ring
  have hall : ∀ t, 0 < t → 𝒢.N ((X - Y) t) ≤ 4 * 𝒢.C * D * t := by
    intro t ht
    have hq : Tendsto (fun m : ℕ => (⌊t * m⌋₊ : ℝ) / m) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop ht.le).comp tendsto_natCast_atTop_atTop
    have hcont : Tendsto (fun m : ℕ => 𝒢.N ((X - Y) ((⌊t * m⌋₊ : ℝ) / m))) atTop
        (𝓝 (𝒢.N ((X - Y) t))) :=
      (𝒢.continuous.tendsto _).comp (((X - Y).continuous.tendsto t).comp hq)
    refine le_of_tendsto_of_tendsto hcont (hq.const_mul (4 * 𝒢.C * D)) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have e : (X - Y) ((⌊t * m⌋₊ : ℝ) / m) = (X - Y) (1 / m) ^ ⌊t * m⌋₊ := by
      rw [← map_natCast_mul]; congr 1; ring
    rw [e]
    calc 𝒢.N ((X - Y) (1 / m) ^ ⌊t * m⌋₊) ≤ ⌊t * m⌋₊ * 𝒢.N ((X - Y) (1 / m)) := 𝒢.N_pow_le _ _
      _ ≤ ⌊t * m⌋₊ * (4 * 𝒢.C * D / m) := by gcongr; exact step m hm
      _ = 4 * 𝒢.C * D * ((⌊t * m⌋₊ : ℝ) / m) := by ring
  exact norm_le_of_forall fun t ht => by
    have := hall t ht; linarith
theorem d_le_norm_sub {X Y : LieAlg 𝒢} (hX : ‖X‖ ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hY : ‖Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹) : 𝒢.d (X 1) (Y 1) ≤ 2 * ‖X - Y‖ := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  set r₀ : ℝ := (8 * 𝒢.C ^ 2)⁻¹ with hr₀_def
  have hr0 : 0 ≤ r₀ := by positivity
  have hr4 : r₀ ≤ (4 * 𝒢.C ^ 2)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
  have lipX' : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam (-X) s) ≤ r₀ * |s| := fun s _ =>
    (norm_neg_apply_le X s).trans (by gcongr)
  have lipY : ∀ s, |s| ≤ 1 → 𝒢.N (toOneParam Y s) ≤ r₀ * |s| := fun s _ =>
    (N_apply_le Y s).trans (by gcongr)
  have hr8 : r₀ * 1 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by rw [mul_one]
  have hbound : ∀ n : ℕ, 1 ≤ n →
      𝒢.d (X 1) (Y 1) ≤ 2 * ‖X - Y‖ + 8 * 𝒢.C * r₀ ^ 2 / n := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set s : ℝ := 1 / n with hs_def
    have hs_abs : |s| = 1 / n := abs_of_pos (by positivity)
    have hs1 : |s| ≤ 1 := by rw [hs_abs]; exact div_le_one_of_le₀ hn1 hn0.le
    have e1 : ∀ Z : LieAlg 𝒢, Z s ^ n = Z 1 := fun Z => by
      rw [← map_natCast_mul, hs_def, mul_one_div_cancel hn0.ne']
    have hsmall : ∀ Z : LieAlg 𝒢, ‖Z‖ ≤ r₀ → (n : ℝ) * 𝒢.N (Z s) ≤ (4 * 𝒢.C ^ 2)⁻¹ :=
      fun Z hZ => by
        have := N_apply_le Z s
        rw [hs_abs] at this
        calc (n : ℝ) * 𝒢.N (Z s) ≤ n * (r₀ * (1 / n)) := by gcongr; exact this.trans (by gcongr)
          _ = r₀ := by field_simp
          _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hr4
    have hb := 𝒢.d_pow_le_mul_d (hsmall X hX) (hsmall Y hY)
    rw [e1, e1] at hb
    have p22 := 𝒢.d_mul_add_le_sq hr0 lipX' lipY hr8 hs1
    have e2 : OneParam.add (toOneParam (-X)) (toOneParam Y) s = (-X + Y) s := rfl
    rw [e2] at p22
    have e3 : 𝒢.d (X s) (Y s) = 𝒢.N ((-X) s * Y s) := by
      rw [WeakGleasonNorm.d_def, neg_apply, map_neg]
    have hnorm : ‖-X + Y‖ = ‖X - Y‖ := by rw [neg_add_eq_sub, norm_sub_rev]
    have hN := N_apply_le (-X + Y) s
    rw [hnorm, hs_abs] at hN
    have htri := 𝒢.d_triangle 1 ((-X + Y) s) ((-X) s * Y s)
    rw [𝒢.d_one_left, 𝒢.d_one_left, 𝒢.d_comm] at htri
    have hds : 𝒢.d (X s) (Y s) ≤ ‖X - Y‖ * (1 / n) + 4 * 𝒢.C * r₀ ^ 2 * s ^ 2 := by
      show 𝒢.d (toOneParam X s) (toOneParam Y s) ≤ _
      rw [show toOneParam X s = X s from rfl, show toOneParam Y s = Y s from rfl, e3]
      have : 𝒢.d (toOneParam (-X) s * toOneParam Y s) ((-X + Y) s) ≤ 4 * 𝒢.C * r₀ ^ 2 * s ^ 2 :=
        p22
      change 𝒢.d ((-X) s * Y s) ((-X + Y) s) ≤ _ at this
      linarith
    calc 𝒢.d (X 1) (Y 1) ≤ 2 * n * 𝒢.d (X s) (Y s) := hb
      _ ≤ 2 * n * (‖X - Y‖ * (1 / n) + 4 * 𝒢.C * r₀ ^ 2 * s ^ 2) := by gcongr
      _ = 2 * ‖X - Y‖ + 8 * 𝒢.C * r₀ ^ 2 / n := by rw [hs_def]; field_simp; ring
  have hR : Tendsto (fun n : ℕ => 2 * ‖X - Y‖ + 8 * 𝒢.C * r₀ ^ 2 / n) atTop
      (𝓝 (2 * ‖X - Y‖ + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hR
  exact ge_of_tendsto hR ((eventually_ge_atTop 1).mono hbound)
theorem isCompact_closedBall_of_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hK : IsCompact {g | 𝒢.N g ≤ r}) : IsCompact (Metric.closedBall (0 : LieAlg 𝒢) r) := by
  classical
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro 𝒰 hball
  set F : LieAlg 𝒢 → OneParam G := fun i => if ‖i‖ ≤ r then toOneParam i else OneParam.one
    with hF_def
  have hF : ∀ i t, |t| ≤ 1 → 𝒢.N (F i t) ≤ r * |t| := by
    intro i t _
    by_cases hi : ‖i‖ ≤ r
    · simp only [hF_def, hi, ↓reduceIte]
      exact (N_apply_le i t).trans (by gcongr)
    · simp only [hF_def, hi, ↓reduceIte, OneParam.one_apply, 𝒢.N_one]
      exact mul_nonneg hr0 (abs_nonneg t)
  have hK' : IsCompact {g | 𝒢.N g ≤ r * 1} := by simpa using hK
  obtain ⟨Y, hYlim, hYb⟩ := 𝒢.exists_ultralimit_oneParam 𝒰 F one_pos hK' hF
  set φ : LieAlg 𝒢 := ofOneParam Y with hφ_def
  have hφ : ‖φ‖ ≤ r := norm_le_of_forall_abs fun t =>
    𝒢.N_le_of_isLip one_pos (fun s hs => hYb s (abs_le.1 hs)) t
  refine ⟨φ, mem_closedBall_zero_iff.2 hφ, ?_⟩
  have hd : Tendsto (fun i => 𝒢.d (F i 1) (Y 1)) (𝒰 : Filter (LieAlg 𝒢)) (𝓝 0) := by
    have h := (𝒢.continuous_d_left (Y 1)).continuousAt.tendsto.comp
      (hYlim 1 ⟨by norm_num, le_rfl⟩)
    rw [𝒢.d_self] at h
    exact h
  have hnorm : Tendsto (fun i => ‖i - φ‖) (𝒰 : Filter (LieAlg 𝒢)) (𝓝 0) := by
    have hd' := hd.const_mul (4 * 𝒢.C)
    rw [mul_zero] at hd'
    refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ hd'
    filter_upwards [hball] with i hi
    have hi' : ‖i‖ ≤ r := mem_closedBall_zero_iff.1 hi
    have hFi : F i = toOneParam i := by simp only [hF_def, hi', ↓reduceIte]
    rw [hFi]
    exact norm_sub_le_d (hi'.trans hr) (hφ.trans hr)
  exact Filter.tendsto_id'.1 (tendsto_iff_norm_sub_tendsto_zero.2 hnorm)
theorem exists_isCompact_closedBall :
    ∃ r > 0, IsCompact (Metric.closedBall (0 : LieAlg 𝒢) r) := by
  obtain ⟨r₀, hr₀, hK⟩ := 𝒢.exists_isCompact_le
  have hC := 𝒢.C_pos
  set r := min r₀ (8 * 𝒢.C ^ 2)⁻¹
  exact ⟨r, lt_min hr₀ (by positivity), isCompact_closedBall_of_le
    (le_min hr₀.le (by positivity)) (min_le_right _ _)
    (𝒢.isCompact_setOf_le_of_le hK (min_le_left _ _))⟩
instance : FiniteDimensional ℝ (LieAlg 𝒢) := by
  obtain ⟨r, hr, h⟩ := exists_isCompact_closedBall (𝒢 := 𝒢)
  exact FiniteDimensional.of_isCompact_closedBall₀ ℝ hr h
theorem continuousAt_exp_of_norm_lt {X₀ : LieAlg 𝒢} (h : ‖X₀‖ < (8 * 𝒢.C ^ 2)⁻¹) :
    ContinuousAt (fun X : LieAlg 𝒢 => X 1) X₀ := by
  rw [ContinuousAt, 𝒢.tendsto_nhds_iff]
  have hball : ∀ᶠ X in 𝓝 X₀, ‖X‖ < (8 * 𝒢.C ^ 2)⁻¹ :=
    (continuous_norm.tendsto X₀).eventually (gt_mem_nhds h)
  have hlim : Tendsto (fun X : LieAlg 𝒢 => 2 * ‖X₀ - X‖) (𝓝 X₀) (𝓝 0) := by
    have h2 : Continuous fun X : LieAlg 𝒢 => ‖X₀ - X‖ := (continuous_const.sub continuous_id).norm
    have := (h2.tendsto X₀).const_mul 2
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun X => 𝒢.d_nonneg _ _) ?_ hlim
  filter_upwards [hball] with X hX
  exact d_le_norm_sub h.le hX.le
theorem continuous_exp : Continuous fun X : LieAlg 𝒢 => X 1 := by
  have hC := 𝒢.C_pos
  refine continuous_iff_continuousAt.2 fun X₀ => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (‖X₀‖ / (8 * 𝒢.C ^ 2)⁻¹)
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (div_nonneg (norm_nonneg _) (by positivity)) hk
  have e : (fun X : LieAlg 𝒢 => X 1) = fun X => ((k : ℝ)⁻¹ • X) 1 ^ k := funext fun X => by
    rw [smul_apply, mul_one, ← map_natCast_mul, mul_inv_cancel₀ hk0.ne']
  rw [e]
  have h1 : ‖(k : ℝ)⁻¹ • X₀‖ < (8 * 𝒢.C ^ 2)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_lt_iff₀ hk0]
    rw [div_lt_iff₀ (by positivity)] at hk; linarith
  exact ((continuousAt_exp_of_norm_lt h1).comp (continuous_const_smul _).continuousAt).pow k
end LieAlg
end HSFormal.GY
end
end
section
noncomputable section
namespace HSFormal.GY
open Filter Topology
variable {G : Type*} [Group G] [TopologicalSpace G]
namespace LieAlg
open OneParam
variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] {𝒢 : GleasonNorm G}
omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
theorem N_apply_one_le (X : LieAlg 𝒢) : 𝒢.N (X 1) ≤ ‖X‖ := by
  simpa using N_apply_le X 1
private theorem image_closedBall_mem_nhds_aux {r : ℝ} (hr : 0 < r)
    (hr₀ : r ≤ (8 * 𝒢.C ^ 2)⁻¹) :
    (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 r ∈ 𝓝 (1 : G) := by
  have hC := 𝒢.C_pos
  have hC1 := 𝒢.one_le_C
  set e : LieAlg 𝒢 → G := fun X => X 1 with he_def
  set K := Metric.closedBall (0 : LieAlg 𝒢) r with hK_def
  have he0 : e 0 = 1 := rfl
  by_contra hnot
  have hseq : ∀ n : ℕ, ∃ g : G, 𝒢.N g < 1 / ((n : ℝ) + 1) ∧ g ∉ e '' K := by
    intro n
    by_contra h
    push Not at h
    exact hnot (Filter.mem_of_superset (𝒢.setOf_lt_mem_nhds (by positivity)) fun g hg => h g hg)
  choose g hgN hgK using hseq
  have hKc : IsCompact K := isCompact_closedBall 0 r
  have hmin : ∀ n, ∃ ψ ∈ K, IsMinOn (fun X => 𝒢.d (g n) (e X)) K ψ := fun n =>
    hKc.exists_isMinOn ⟨0, Metric.mem_closedBall_self hr.le⟩
      ((𝒢.continuous_d_right _).comp continuous_exp).continuousOn
  choose ψ hψK hψmin using hmin
  set h : ℕ → G := fun n => e (ψ n) with hh_def
  set k : ℕ → G := fun n => (h n)⁻¹ * g n with hk_def
  have hgk : ∀ n, g n = h n * k n := fun n => by simp [hk_def]
  have hkd : ∀ n, 𝒢.N (k n) = 𝒢.d (g n) (h n) := fun n => by
    rw [𝒢.d_comm]; rfl
  have hkg : ∀ n, 𝒢.N (k n) ≤ 𝒢.N (g n) := fun n => by
    rw [hkd]
    have := (isMinOn_iff.1 (hψmin n)) 0 (Metric.mem_closedBall_self hr.le)
    simpa [he0] using this
  have hkpos : ∀ n, 0 < 𝒢.N (k n) := fun n => by
    refine 𝒢.N_pos fun h1 => hgK n ⟨ψ n, hψK n, ?_⟩
    have : g n = h n := by rw [hgk n, h1, mul_one]
    exact this.symm
  have hhg : ∀ n, 𝒢.N (h n) ≤ 2 * 𝒢.N (g n) := fun n => by
    have := 𝒢.d_triangle 1 (g n) (h n)
    rw [𝒢.d_one_left, 𝒢.d_one_left, ← hkd] at this
    linarith [hkg n]
  have hψh : ∀ n, ‖ψ n‖ ≤ 4 * 𝒢.C * 𝒢.N (h n) := fun n => by
    have hψr : ‖ψ n‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := (mem_closedBall_zero_iff.1 (hψK n)).trans hr₀
    have := norm_sub_le_d hψr (by rw [norm_zero']; positivity)
    rwa [sub_zero, zero_apply, 𝒢.d_one_right] at this
  have hg0 : Tendsto (fun n => 𝒢.N (g n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => 𝒢.nonneg _) (fun n => (hgN n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hk0 : Tendsto (fun n => 𝒢.N (k n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => 𝒢.nonneg _) hkg hg0
  have hh0 : Tendsto (fun n => 𝒢.N (h n)) atTop (𝓝 0) := by
    have := hg0.const_mul 2; rw [mul_zero] at this
    exact squeeze_zero (fun n => 𝒢.nonneg _) hhg this
  have hψ0 : Tendsto (fun n => ‖ψ n‖) atTop (𝓝 0) := by
    have := hh0.const_mul (4 * 𝒢.C); rw [mul_zero] at this
    exact squeeze_zero (fun n => norm_nonneg _) hψh this
  obtain ⟨rK, hrK, hKK⟩ := 𝒢.exists_isCompact_le
  set ε₁ : ℝ := min rK (4 * 𝒢.C ^ 3)⁻¹ with hε₁_def
  have hε₁ : 0 < ε₁ := lt_min hrK (by positivity)
  have hε₁C : 𝒢.C * ε₁ ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    calc 𝒢.C * ε₁ ≤ 𝒢.C * (4 * 𝒢.C ^ 3)⁻¹ := by gcongr; exact min_le_right _ _
      _ = (4 * 𝒢.C ^ 2)⁻¹ := by field_simp
  have hε₁4 : ε₁ ≤ (4 * 𝒢.C ^ 2)⁻¹ := le_trans (le_mul_of_one_le_left hε₁.le hC1) hε₁C
  have hε₁2 : ε₁ ≤ (2 * 𝒢.C ^ 2)⁻¹ := hε₁4.trans (inv_anti₀ (by positivity) (by nlinarith))
  set M : ℕ → ℕ := fun n => ⌊ε₁ / 𝒢.N (k n)⌋₊ with hM_def
  have hMtop : Tendsto M atTop atTop := by
    have h1 : Tendsto (fun n => 𝒢.N (k n)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hk0, Eventually.of_forall hkpos⟩
    have h2 := (h1.inv_tendsto_nhdsGT_zero).const_mul_atTop hε₁
    refine tendsto_nat_floor_atTop.comp (h2.congr fun n => ?_)
    simp [div_eq_mul_inv]
  have hx : ∀ n, ∀ j ≤ M n, 𝒢.N (k n ^ j) ≤ ε₁ := fun n j hj => by
    have hfl := Nat.floor_le (div_nonneg hε₁.le (hkpos n).le : 0 ≤ ε₁ / 𝒢.N (k n))
    have hj' : (j : ℝ) ≤ M n := by exact_mod_cast hj
    calc 𝒢.N (k n ^ j) ≤ j * 𝒢.N (k n) := 𝒢.N_pow_le _ _
      _ ≤ (ε₁ / 𝒢.N (k n)) * 𝒢.N (k n) :=
          mul_le_mul_of_nonneg_right (hj'.trans hfl) (𝒢.nonneg _)
      _ = ε₁ := by field_simp [(hkpos n).ne']
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (𝒰 : Filter ℕ) ≤ atTop := hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  obtain ⟨φ, hφlim, hφN⟩ := 𝒢.exists_ultralimit 𝒰 k M (hMtop.mono_left hU) hε₁2
    (𝒢.isCompact_setOf_le_of_le hKK (min_le_left _ _)) hx
  set Φ : LieAlg 𝒢 := ofOneParam φ with hΦ_def
  have hΦ : ‖Φ‖ ≤ 𝒢.C * ε₁ := norm_le_of_forall_abs fun t =>
    𝒢.N_le_of_isLip one_pos (fun s hs => hφN s (abs_le.1 hs)) t
  have hφ1 : Tendsto (fun n => k n ^ M n) (𝒰 : Filter ℕ) (𝓝 (φ 1)) := by
    have := hφlim 1 ⟨by norm_num, le_rfl⟩
    simpa only [one_mul, Int.floor_natCast, zpow_natCast] using this
  obtain ⟨δ, hδ, A, hA⟩ := 𝒢.dist_mul_add_le
  set A' := max A 0
  have hev1 : ∀ᶠ n in (𝒰 : Filter ℕ), 1 ≤ M n :=
    (hMtop.mono_left hU).eventually (eventually_ge_atTop 1)
  have hMr : Tendsto (fun n => 𝒢.C * ε₁ / (M n : ℝ)) (𝒰 : Filter ℕ) (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (hMtop.mono_left hU)).const_div_atTop _
  have hev2 : ∀ᶠ n in (𝒰 : Filter ℕ), ‖ψ n‖ < min (r / 2) δ :=
    (hψ0.mono_left hU).eventually (gt_mem_nhds (lt_min (half_pos hr) hδ))
  have hev3 : ∀ᶠ n in (𝒰 : Filter ℕ), 𝒢.C * ε₁ / (M n : ℝ) < min (r / 2) δ :=
    hMr.eventually (gt_mem_nhds (lt_min (half_pos hr) hδ))
  have hbr : Tendsto (fun n => 2 * 𝒢.C * 𝒢.d (k n ^ M n) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁))
      (𝒰 : Filter ℕ) (𝓝 (2 * 𝒢.C * 𝒢.d (φ 1) (φ 1) + A' * 0 * (𝒢.C * ε₁))) :=
    (((𝒢.continuous_d_left (φ 1)).continuousAt.tendsto.comp hφ1).const_mul _).add
      (((hh0.mono_left hU).const_mul A').mul_const _)
  simp only [𝒢.d_self, mul_zero, zero_mul, add_zero] at hbr
  have hev4 : ∀ᶠ n in (𝒰 : Filter ℕ),
      2 * 𝒢.C * 𝒢.d (k n ^ M n) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁) < ε₁ / 2 :=
    hbr.eventually (gt_mem_nhds (half_pos hε₁))
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
  set m : ℕ := M n with hm_def
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hn1
  set Φm : LieAlg 𝒢 := (m : ℝ)⁻¹ • Φ with hΦm_def
  have hΦm : ‖Φm‖ ≤ 𝒢.C * ε₁ / m := by
    rw [hΦm_def, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, inv_mul_eq_div]
    gcongr
  set W : LieAlg 𝒢 := ψ n + Φm with hW_def
  have hWK : W ∈ K := by
    rw [hK_def, mem_closedBall_zero_iff]
    calc ‖W‖ ≤ ‖ψ n‖ + ‖Φm‖ := norm_add_le _ _
      _ ≤ r / 2 + r / 2 := by
          gcongr
          · exact hn2.le.trans (min_le_left _ _)
          · exact hΦm.trans (hn3.le.trans (min_le_left _ _))
      _ = r := by ring
  have hmin' := (isMinOn_iff.1 (hψmin n)) W hWK
  have hi : 𝒢.d (g n) (h n * e Φm) = 𝒢.d (k n) (e Φm) := by rw [hgk n, 𝒢.d_mul_left]
  have heΦm : e Φm = φ (m : ℝ)⁻¹ := by
    show φ ((m : ℝ)⁻¹ * 1) = _; rw [mul_one]
  have hNeΦm : 𝒢.N (e Φm) ≤ 𝒢.C * ε₁ / m := (N_apply_one_le Φm).trans hΦm
  have hpow : e Φm ^ m = φ 1 := by
    rw [heΦm, ← OneParam.map_natCast_mul, mul_inv_cancel₀ hm0.ne']
  have hkm : (m : ℝ) * 𝒢.N (k n) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    have hfl := Nat.floor_le (div_nonneg hε₁.le (hkpos n).le : 0 ≤ ε₁ / 𝒢.N (k n))
    calc (m : ℝ) * 𝒢.N (k n) ≤ (ε₁ / 𝒢.N (k n)) * 𝒢.N (k n) :=
          mul_le_mul_of_nonneg_right hfl (𝒢.nonneg _)
      _ = ε₁ := by field_simp [(hkpos n).ne']
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hε₁4
  have hΦmm : (m : ℝ) * 𝒢.N (e Φm) ≤ (4 * 𝒢.C ^ 2)⁻¹ := by
    calc (m : ℝ) * 𝒢.N (e Φm) ≤ m * (𝒢.C * ε₁ / m) := by gcongr
      _ = 𝒢.C * ε₁ := by field_simp
      _ ≤ (4 * 𝒢.C ^ 2)⁻¹ := hε₁C
  have h16 := 𝒢.mul_d_le_d_pow hkm hΦmm
  rw [hpow] at h16
  have h22 := hA (toOneParam (ψ n)) (toOneParam Φm) fun t ht =>
    ⟨(N_apply_le (ψ n) t).trans (by
        have : |t| ≤ 1 := abs_le.2 ht
        calc ‖ψ n‖ * |t| ≤ ‖ψ n‖ * 1 := by gcongr
          _ ≤ δ := by rw [mul_one]; exact hn2.le.trans (min_le_right _ _)),
     (N_apply_le Φm t).trans (by
        have : |t| ≤ 1 := abs_le.2 ht
        calc ‖Φm‖ * |t| ≤ ‖Φm‖ * 1 := by gcongr
          _ ≤ δ := by rw [mul_one]; exact hΦm.trans (hn3.le.trans (min_le_right _ _)))⟩
  change 𝒢.d (h n * e Φm) (e W) ≤ A * 𝒢.N (h n) * 𝒢.N (e Φm) at h22
  have h22' : 𝒢.d (h n * e Φm) (e W) ≤ A' * 𝒢.N (h n) * (𝒢.C * ε₁ / m) := by
    refine h22.trans ?_
    have h0 := 𝒢.nonneg (h n)
    have h0' := 𝒢.nonneg (e Φm)
    have hA' : 0 ≤ A' * 𝒢.N (h n) := mul_nonneg (le_max_right _ _) h0
    calc A * 𝒢.N (h n) * 𝒢.N (e Φm) ≤ A' * 𝒢.N (h n) * 𝒢.N (e Φm) := by
          gcongr; exact le_max_left _ _
      _ ≤ A' * 𝒢.N (h n) * (𝒢.C * ε₁ / m) := mul_le_mul_of_nonneg_left hNeΦm hA'
  have hupper : 𝒢.d (g n) (e W) < ε₁ / (2 * m) := by
    have t := 𝒢.d_triangle (g n) (h n * e Φm) (e W)
    rw [hi] at t
    have hd : 𝒢.d (k n) (e Φm) ≤ 2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) / m := by
      rw [le_div_iff₀ hm0]; linarith
    have : 𝒢.d (g n) (e W) ≤
        (2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁)) / m := by
      have e1 : (2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) + A' * 𝒢.N (h n) * (𝒢.C * ε₁)) / m =
          2 * 𝒢.C * 𝒢.d (k n ^ m) (φ 1) / m + A' * 𝒢.N (h n) * (𝒢.C * ε₁ / m) := by ring
      rw [e1]; linarith
    calc 𝒢.d (g n) (e W) ≤ _ := this
      _ < (ε₁ / 2) / m := by gcongr
      _ = ε₁ / (2 * m) := by ring
  have hlower : ε₁ / (2 * m) ≤ 𝒢.d (g n) (e (ψ n)) := by
    rw [← hkd n]
    have hlt : ε₁ / 𝒢.N (k n) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hn1
    rw [div_lt_iff₀ (hkpos n)] at hlt
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hkpos n]
  linarith
theorem image_closedBall_mem_nhds {r : ℝ} (hr : 0 < r) :
    (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 r ∈ 𝓝 (1 : G) := by
  have hC := 𝒢.C_pos
  refine Filter.mem_of_superset (image_closedBall_mem_nhds_aux (lt_min hr (by positivity))
    (min_le_right r (8 * 𝒢.C ^ 2)⁻¹)) ?_
  exact Set.image_mono (Metric.closedBall_subset_closedBall (min_le_left _ _))
theorem injOn_exp {r : ℝ} (hr : r ≤ (8 * 𝒢.C ^ 2)⁻¹) :
    Set.InjOn (fun X : LieAlg 𝒢 => X 1) (Metric.closedBall 0 r) := by
  intro X hX Y hY hXY
  have hX' : ‖X‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := (mem_closedBall_zero_iff.1 hX).trans hr
  have hY' : ‖Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := (mem_closedBall_zero_iff.1 hY).trans hr
  have := norm_sub_le_d hX' hY'
  simp only at hXY
  rw [hXY, 𝒢.d_self, mul_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
theorem exists_chart_radius : ∃ r₁ > 0, ∃ ρ₀ > 0, 2 * r₁ ≤ ρ₀ ∧ 2 * r₁ ≤ (8 * 𝒢.C ^ 2)⁻¹ ∧
    {g | 𝒢.N g < ρ₀} ⊆ (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 (8 * 𝒢.C ^ 2)⁻¹ := by
  have hC := 𝒢.C_pos
  obtain ⟨ρ₀, hρ₀, hsub⟩ := 𝒢.small_subset _ (image_closedBall_mem_nhds (𝒢 := 𝒢)
    (by positivity : (0 : ℝ) < (8 * 𝒢.C ^ 2)⁻¹))
  refine ⟨min ρ₀ (8 * 𝒢.C ^ 2)⁻¹ / 2, by positivity, ρ₀, hρ₀, ?_, ?_, hsub⟩
  · linarith [min_le_left ρ₀ (8 * 𝒢.C ^ 2)⁻¹]
  · linarith [min_le_right ρ₀ (8 * 𝒢.C ^ 2)⁻¹]
theorem isOpen_image_exp {r₁ ρ₀ : ℝ} (h2ρ : 2 * r₁ ≤ ρ₀) (h2r : 2 * r₁ ≤ (8 * 𝒢.C ^ 2)⁻¹)
    (hρ : {g | 𝒢.N g < ρ₀} ⊆ (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 (8 * 𝒢.C ^ 2)⁻¹)
    {V : Set (LieAlg 𝒢)} (hV : V ⊆ Metric.ball 0 r₁) (hVo : IsOpen V) :
    IsOpen ((fun X : LieAlg 𝒢 => X 1) '' V) := by
  have hC := 𝒢.C_pos
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨X₀, hX₀V, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVo X₀ hX₀V
  have hX₀ : ‖X₀‖ < r₁ := mem_ball_zero_iff.1 (hV hX₀V)
  have hr₁ : 0 < r₁ := lt_of_le_of_lt (norm_nonneg _) hX₀
  set σ : ℝ := min (ε / (8 * 𝒢.C)) (r₁ / 2) with hσ_def
  have hσ : 0 < σ := lt_min (by positivity) (half_pos hr₁)
  have hnb : (fun z => X₀ 1 * z) '' ((fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 σ) ∈
      𝓝 (X₀ 1) := by
    rw [← map_mul_left_nhds_one]
    exact image_mem_map (image_closedBall_mem_nhds hσ)
  refine Filter.mem_of_superset hnb ?_
  rintro _ ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
  have hZσ : ‖Z‖ ≤ σ := mem_closedBall_zero_iff.1 hZ
  have hNg : 𝒢.N (X₀ 1 * Z 1) < ρ₀ := by
    have h1 := 𝒢.mul_le (X₀ 1) (Z 1)
    have h2 := N_apply_one_le X₀
    have h3 := N_apply_one_le Z
    have h4 : σ ≤ r₁ / 2 := min_le_right _ _
    linarith
  obtain ⟨W, hW, hWg⟩ := hρ hNg
  refine ⟨W, hball ?_, hWg⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hW' : ‖W‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := mem_closedBall_zero_iff.1 hW
  have hX₀' : ‖X₀‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by linarith
  have := norm_sub_le_d hW' hX₀'
  simp only at hWg
  rw [hWg, 𝒢.d_mul_self] at this
  have h3 := N_apply_one_le Z
  have h5 : σ ≤ ε / (8 * 𝒢.C) := min_le_left _ _
  calc ‖W - X₀‖ ≤ 4 * 𝒢.C * 𝒢.N (Z 1) := this
    _ ≤ 4 * 𝒢.C * (ε / (8 * 𝒢.C)) := by gcongr; linarith
    _ = ε / 2 := by field_simp; ring
    _ < ε := half_lt_self hε
variable (𝒢) in
def chartRadius : ℝ := Classical.choose (exists_chart_radius (𝒢 := 𝒢))
theorem chartRadius_spec : 0 < chartRadius 𝒢 ∧ ∃ ρ₀ > 0, 2 * chartRadius 𝒢 ≤ ρ₀ ∧
    2 * chartRadius 𝒢 ≤ (8 * 𝒢.C ^ 2)⁻¹ ∧
    {g | 𝒢.N g < ρ₀} ⊆ (fun X : LieAlg 𝒢 => X 1) '' Metric.closedBall 0 (8 * 𝒢.C ^ 2)⁻¹ :=
  Classical.choose_spec (exists_chart_radius (𝒢 := 𝒢))
theorem chartRadius_pos : 0 < chartRadius 𝒢 := chartRadius_spec.1
theorem two_mul_chartRadius_le : 2 * chartRadius 𝒢 ≤ (8 * 𝒢.C ^ 2)⁻¹ :=
  chartRadius_spec.2.choose_spec.2.2.1
theorem chartRadius_le : chartRadius 𝒢 ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
  linarith [two_mul_chartRadius_le (𝒢 := 𝒢), chartRadius_pos (𝒢 := 𝒢)]
variable (𝒢) in
def expChart : OpenPartialHomeomorph (LieAlg 𝒢) G :=
  LocalExpStructure.chartOfInjOn (fun X : LieAlg 𝒢 => X 1) continuous_exp Metric.isOpen_ball
    ((injOn_exp chartRadius_le).mono Metric.ball_subset_closedBall)
    fun _ hV hVo => by
      obtain ⟨-, ρ₀, -, h2ρ, h2r, hρ⟩ := chartRadius_spec (𝒢 := 𝒢)
      exact isOpen_image_exp h2ρ h2r hρ hV hVo
@[simp] theorem coe_expChart : ⇑(expChart 𝒢) = fun X : LieAlg 𝒢 => X 1 := rfl
@[simp] theorem expChart_source : (expChart 𝒢).source = Metric.ball 0 (chartRadius 𝒢) := rfl
@[simp] theorem expChart_target :
    (expChart 𝒢).target = (fun X : LieAlg 𝒢 => X 1) '' Metric.ball 0 (chartRadius 𝒢) := rfl
theorem exp_c11 : ∃ δ > 0, ∃ K : ℝ, ∀ X Y : LieAlg 𝒢, ‖X‖ < δ → ‖Y‖ < δ →
    X 1 * Y 1 ∈ (expChart 𝒢).target ∧
      ‖(expChart 𝒢).symm (X 1 * Y 1) - (X + Y)‖ ≤ K * ‖X‖ * ‖Y‖ := by
  have hC := 𝒢.C_pos
  have hr₁ := chartRadius_pos (𝒢 := 𝒢)
  have hr₁8 := chartRadius_le (𝒢 := 𝒢)
  obtain ⟨δ₂₂, hδ₂₂, A, hA⟩ := 𝒢.dist_mul_add_le
  set A' := max A 0
  have htarget : (expChart 𝒢).target ∈ 𝓝 (1 : G) := by
    refine (expChart 𝒢).open_target.mem_nhds ?_
    exact ⟨0, Metric.mem_ball_self hr₁, rfl⟩
  obtain ⟨ρ₁, hρ₁, hsub⟩ := 𝒢.small_subset _ htarget
  set δ : ℝ := min (chartRadius 𝒢 / 2) (min (ρ₁ / 2) δ₂₂) with hδ_def
  have hδ : 0 < δ := lt_min (half_pos hr₁) (lt_min (half_pos hρ₁) hδ₂₂)
  have hδ1 : δ ≤ chartRadius 𝒢 / 2 := min_le_left _ _
  have hδ2 : δ ≤ ρ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ δ₂₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, 4 * 𝒢.C * A', fun X Y hX hY => ?_⟩
  have hmem : X 1 * Y 1 ∈ (expChart 𝒢).target := by
    refine hsub ?_
    show 𝒢.N (X 1 * Y 1) < ρ₁
    have := 𝒢.mul_le (X 1) (Y 1)
    linarith [N_apply_one_le X, N_apply_one_le Y]
  refine ⟨hmem, ?_⟩
  set W := (expChart 𝒢).symm (X 1 * Y 1) with hW_def
  have hWs : W ∈ (expChart 𝒢).source := (expChart 𝒢).map_target hmem
  have hWe : W 1 = X 1 * Y 1 := (expChart 𝒢).right_inv hmem
  have hW8 : ‖W‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ :=
    (mem_ball_zero_iff.1 hWs).le.trans hr₁8
  have hXY8 : ‖X + Y‖ ≤ (8 * 𝒢.C ^ 2)⁻¹ := by
    have := norm_add_le X Y; linarith
  have hb := norm_sub_le_d hW8 hXY8
  rw [hWe] at hb
  have h22 := hA (toOneParam X) (toOneParam Y) fun t ht =>
    ⟨(N_apply_le X t).trans (by
        calc ‖X‖ * |t| ≤ ‖X‖ * 1 := by gcongr; exact abs_le.2 ht
          _ ≤ δ₂₂ := by linarith),
     (N_apply_le Y t).trans (by
        calc ‖Y‖ * |t| ≤ ‖Y‖ * 1 := by gcongr; exact abs_le.2 ht
          _ ≤ δ₂₂ := by linarith)⟩
  change 𝒢.d (X 1 * Y 1) ((X + Y) 1) ≤ A * 𝒢.N (X 1) * 𝒢.N (Y 1) at h22
  have h22' : 𝒢.d (X 1 * Y 1) ((X + Y) 1) ≤ A' * ‖X‖ * ‖Y‖ := by
    refine h22.trans ?_
    have h0 := 𝒢.nonneg (X 1)
    have h0' := 𝒢.nonneg (Y 1)
    calc A * 𝒢.N (X 1) * 𝒢.N (Y 1) ≤ A' * 𝒢.N (X 1) * 𝒢.N (Y 1) := by
          gcongr; exact le_max_left _ _
      _ ≤ A' * ‖X‖ * ‖Y‖ := by
          have hA' : 0 ≤ A' := le_max_right _ _
          gcongr
          · exact N_apply_one_le X
          · exact N_apply_one_le Y
  calc ‖W - (X + Y)‖ ≤ 4 * 𝒢.C * 𝒢.d (X 1 * Y 1) ((X + Y) 1) := hb
    _ ≤ 4 * 𝒢.C * (A' * ‖X‖ * ‖Y‖) := by gcongr
    _ = 4 * 𝒢.C * A' * ‖X‖ * ‖Y‖ := by ring
variable (𝒢) in
def localExpStructure : LocalExpStructure G (LieAlg 𝒢) where
  exp X := X 1
  continuous_exp := continuous_exp
  exp_add_smul X s t := by
    simp only [smul_apply, mul_one]
    exact LieAlg.map_add X s t
  chart := expChart 𝒢
  chart_coe := rfl
  zero_mem_source := Metric.mem_ball_self chartRadius_pos
  c11 := exp_c11
  conj g := ⟨LinearMap.toContinuousLinearMap (conj g), fun X => by
    simp [conj_apply]⟩
@[simp] theorem localExpStructure_exp (X : LieAlg 𝒢) : (localExpStructure 𝒢).exp X = X 1 := rfl
end LieAlg
namespace GleasonNorm
theorem exists_localExpStructure [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (𝒢 : GleasonNorm G) : ∃ d : ℕ, Nonempty (LocalExpStructure G (EuclideanSpace ℝ (Fin d))) :=
  ⟨Module.finrank ℝ (LieAlg 𝒢), ⟨(LieAlg.localExpStructure 𝒢).transport
    (ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm)⟩⟩
end GleasonNorm
end HSFormal.GY
end
end
end

/-! ### Part: Base -/
section
open Set Filter Topology NormedSpace
open scoped ContinuousLinearMap

namespace Pi2
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

section alg
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

lemma exp_cont : Continuous (exp : A → A) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  exact exp_continuous

lemma exp_add_comm' {x y : A} (h : Commute x y) : exp (x + y) = exp x * exp y := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  exact exp_add_of_commute h

lemma exp_mul_neg (x : A) : exp x * exp (-x) = 1 := by
  rw [← exp_add_comm' (Commute.neg_right (Commute.refl x)), add_neg_cancel, exp_zero]

lemma exp_neg_mul (x : A) : exp (-x) * exp x = 1 := by
  simpa using exp_mul_neg (-x)

lemma exp_contDiff {n : WithTop ℕ∞} : ContDiff ℝ n (exp : A → A) :=
  contDiff_iff_contDiffAt.2 fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt

lemma exp_diff (x : A) : HasStrictFDerivAt (exp : A → A) (fderiv ℝ exp x) x :=
  ((exp_contDiff (n := 1)).contDiffAt (x := x)).hasStrictFDerivAt one_ne_zero

lemma exp_commute (x : A) : x * exp x = exp x * x := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  exact (Commute.refl x).exp_right

/-- Differentiating `Z exp Z = exp Z Z`. -/
lemma dexp_comm (x y : A) :
    y * exp x + x * fderiv ℝ exp x y = fderiv ℝ exp x y * x + exp x * y := by
  have h := (exp_diff x).hasFDerivAt
  have h1 := (hasFDerivAt_id (𝕜 := ℝ) x).mul' h
  have h2 := h.mul' (hasFDerivAt_id (𝕜 := ℝ) x)
  have e : (fun z : A => id z * exp z) = fun z => exp z * id z := by
    funext z; exact exp_commute z
  have h3 := (h1.congr_of_eventuallyEq (f₁ := fun z : A => exp z * id z)
    (Eventually.of_forall fun z => (exp_commute z).symm)).unique h2
  have := congrArg (fun T : A →L[ℝ] A => T y) h3
  simpa [add_comm] using this

/-- If `y` commutes with `x` then the derivative of `exp` is the expected one. -/
lemma dexp_of_comm {x y : A} (h : Commute x y) : fderiv ℝ exp x y = exp x * y := by
  have h1 : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const y).const_add x
  have h2 : HasDerivAt (fun t : ℝ => exp (x + t • y)) (fderiv ℝ exp x y) 0 := by
    have := (exp_diff x).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) this h1 (by simp)
  have h3 : HasDerivAt (fun t : ℝ => exp (t • y)) y 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) y (0:ℝ)
  have h4 : (fun t : ℝ => exp (x + t • y)) = fun t => exp x * exp (t • y) := by
    funext t; exact exp_add_comm' (h.smul_right t)
  rw [h4] at h2
  exact h2.unique (h3.const_mul (exp x))

/-- Regular points are not critical. -/
lemma dexp_inj {x y : A} (hr : exp x * y = y * exp x → Commute x y)
    (h : fderiv ℝ exp x y = 0) : y = 0 := by
  have h1 := dexp_comm x y
  rw [h] at h1
  simp only [mul_zero, add_zero, zero_mul, zero_add] at h1
  have h2 := dexp_of_comm (hr h1.symm)
  rw [h] at h2
  calc y = exp (-x) * (exp x * y) := by rw [← mul_assoc, exp_neg_mul, one_mul]
    _ = 0 := by rw [← h2, mul_zero]

end alg

abbrev End (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] := V →L[ℝ] V

lemma skew_inner {X : End V} (h : star X = -X) (v w : V) :
    inner ℝ (X v) w = - inner ℝ v (X w) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, h]
  simp

/-- A vector with `X² v = -θ² v` is rotated by `exp X`. -/
lemma exp_rot {X : End V} {v : V} {θ : ℝ} (hθ : θ ≠ 0) (h : X (X v) = -(θ ^ 2) • v) :
    exp X v = Real.cos θ • v + (Real.sin θ / θ) • X v := by
  let w : ℝ → V := fun t => Real.cos (θ * t) • v + (Real.sin (θ * t) / θ) • X v
  have hw : ∀ t, HasDerivAt w (X (w t)) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => θ * t) θ t := by simpa using (hasDerivAt_id t).const_mul θ
    have hc := (hl.cos.smul_const v).add ((hl.sin.div_const θ).smul_const (X v))
    have e1 : X (w t) = (-Real.sin (θ * t) * θ) • v + (Real.cos (θ * t) * θ / θ) • X v := by
      simp only [w, map_add, map_smul, h, smul_smul]
      rw [add_comm]
      congr 1
      · congr 1; field_simp
      · congr 1; field_simp
    rw [e1]; exact hc
  have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • (-X)) (w t)) 0 t := by
    intro t
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) t
    have h2 := h1.clm_apply (hw t)
    convert h2 using 1
    simp
  have hc := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt) (fun t => (he t).deriv) 1 0
  simp only [one_smul, zero_smul, exp_zero] at hc
  have hw1 : w 1 = Real.cos θ • v + (Real.sin θ / θ) • X v := by simp [w]
  have hw0 : w 0 = v := by simp [w]
  rw [hw0] at hc
  have h3 : exp X (exp (-X) (w 1)) = exp X v := by rw [hc]; rfl
  rw [← ContinuousLinearMap.mul_apply, exp_mul_neg] at h3
  rw [← h3, ← hw1]; rfl

/-- If the norm of a skew `X` is `θ`, then `2 cos θ` is an eigenvalue of `exp X + exp (-X)`. -/
lemma gap_vec [FiniteDimensional ℝ V] {X : End V} (hs : star X = -X) (h0 : X ≠ 0) :
    ∃ v : V, v ≠ 0 ∧ exp X v + star (exp X) v = (2 * Real.cos ‖X‖) • v := by
  have hn : ‖X‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hV : Nontrivial V := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    exact h0 (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)
  obtain ⟨v, hv, hmax⟩ := (isCompact_sphere (0:V) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) (X.continuous.norm.continuousOn)
  have hv1 : ‖v‖ = 1 := by simpa using hv
  have hXv : ‖X v‖ = ‖X‖ := by
    refine le_antisymm (by simpa [hv1] using X.le_opNorm v) ?_
    refine X.opNorm_le_of_unit_norm (norm_nonneg _) fun w hw => hmax (by simpa using hw)
  have hXX : X (X v) = -(‖X‖ ^ 2) • v := by
    have h1 : ‖X (X v)‖ ≤ ‖X‖ ^ 2 := by
      calc _ ≤ ‖X‖ * ‖X v‖ := X.le_opNorm _
        _ = _ := by rw [hXv]; ring
    have h2 : inner ℝ (X (X v)) v = -(‖X‖ ^ 2) := by
      rw [skew_inner hs, real_inner_self_eq_norm_sq, hXv]
    have h3 : ‖X (X v) + (‖X‖ ^ 2) • v‖ ^ 2 ≤ 0 := by
      rw [norm_add_sq_real, inner_smul_right, h2, norm_smul, hv1]
      have : ‖X (X v)‖ ^ 2 ≤ (‖X‖ ^ 2) ^ 2 := by gcongr
      simp only [norm_pow, norm_norm, mul_one]
      nlinarith
    have h4 : X (X v) + (‖X‖ ^ 2) • v = 0 := by
      rw [← norm_eq_zero]; exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h4
  refine ⟨v, fun h => by simp [h] at hv1, ?_⟩
  have h5 : star (exp X) = exp (-X) := by rw [star_exp, hs]
  rw [h5, exp_rot hn hXX, exp_rot (X := -X) hn (by simpa using hXX)]
  simp only [ContinuousLinearMap.neg_apply, smul_neg]
  module
end Pi2
end

/-! ### Part: Loc -/
section
open Set Filter Topology NormedSpace

noncomputable section
namespace Pi2
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]

/-- A closed group `K` of unitary elements with Lie algebra `k`. -/
structure Cpt (k : Submodule ℝ A) (K : Submonoid A) : Prop where
  skew : ∀ X ∈ k, star X = -X
  br : ∀ X ∈ k, ∀ Y ∈ k, X * Y - Y * X ∈ k
  inv : ∀ a ∈ K, star a ∈ K
  uni : ∀ a ∈ K, star a * a = 1
  uni' : ∀ a ∈ K, a * star a = 1
  closed : IsClosed (K : Set A)
  ex : ∀ X ∈ k, exp X ∈ K
  ad : ∀ a ∈ K, ∀ X ∈ k, a * X * star a ∈ k
  nb : ∀ δ > 0, ∃ ε > 0, ∀ a ∈ K, ‖a - 1‖ < ε → ∃ X ∈ k, ‖X‖ < δ ∧ exp X = a

/-- Points of `k` where the derivative of `exp` is injective on `k`. -/
def Om (k : Submodule ℝ A) : Set k :=
  {X | Function.Injective ((fderiv ℝ exp (X : A)).comp k.subtypeL)}

variable [FiniteDimensional ℝ A] {k : Submodule ℝ A} {K : Submonoid A}

lemma Om_open : IsOpen (Om k) := by
  have h1 : Continuous fun X : k => (fderiv ℝ exp (X : A)).comp k.subtypeL := by
    have h2 : Continuous (fderiv ℝ (exp : A → A)) :=
      (exp_contDiff (n := 1)).continuous_fderiv one_ne_zero
    exact (h2.comp continuous_subtype_val).clm_comp continuous_const
  exact (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := k) (F := A)).preimage h1

lemma leftInv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : k →L[ℝ] F) (hf : Function.Injective f) : ∃ P : F →L[ℝ] k, ∀ x, P (f x) = x := by
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  exact ⟨LinearMap.toContinuousLinearMap g, fun x => LinearMap.congr_fun hg x⟩

/-- Local logarithm near `1`. -/
lemma logk (h : Cpt k K) : ∃ L : A → k, HasStrictFDerivAt L (fderiv ℝ L 1) 1 ∧ L 1 = 0 ∧
    (∀ᶠ a in 𝓝 (1 : A), ContinuousAt L a) ∧
    (∀ᶠ X : k in 𝓝 (0 : k), L (exp (X : A)) = X) ∧
    ∀ᶠ a in 𝓝 (1 : A), a ∈ K → exp (L a : A) = a := by
  obtain ⟨P, hP⟩ := leftInv (k := k) k.subtypeL Subtype.val_injective
  let t : k → k := fun Y => P (exp (Y : A))
  have ht : ContDiff ℝ 1 t := P.contDiff.comp ((exp_contDiff).comp k.subtypeL.contDiff)
  have hd : HasStrictFDerivAt t ((ContinuousLinearEquiv.refl ℝ k : k ≃L[ℝ] k) : k →L[ℝ] k) 0 := by
    have h1 : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A) ((0 : k) : A) := by
      simpa using hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
    have h2 := (P.hasStrictFDerivAt).comp (0 : k) (h1.comp (0:k) k.subtypeL.hasStrictFDerivAt)
    have e : ((ContinuousLinearEquiv.refl ℝ k : k ≃L[ℝ] k) : k →L[ℝ] k) =
        P.comp ((1 : A →L[ℝ] A).comp k.subtypeL) := by
      refine ContinuousLinearMap.ext fun x => ?_
      exact (hP x).symm
    rw [e]; exact h2
  let T := hd.toOpenPartialHomeomorph t
  have hT0 : (0 : k) ∈ T.source := hd.mem_toOpenPartialHomeomorph_source
  have hTt : ∀ x, T x = t x := fun x => rfl
  have h0 : t 0 = P 1 := by simp [t]
  have hdi : HasStrictFDerivAt T.symm ((ContinuousLinearEquiv.refl ℝ k).symm : k →L[ℝ] k) (P 1) := by
    rw [← h0]; exact hd.to_localInverse
  refine ⟨fun a => T.symm (P a), ?_, ?_, ?_, ?_, ?_⟩
  · exact (hdi.comp (1 : A) P.hasStrictFDerivAt).hasFDerivAt.fderiv ▸
      (hdi.comp (1 : A) P.hasStrictFDerivAt)
  · change T.symm (P 1) = 0
    rw [← h0, ← hTt]; exact T.left_inv hT0
  · have : ∀ᶠ a in 𝓝 (1 : A), P a ∈ T.target := by
      apply P.continuous.continuousAt.eventually_mem
      rw [← h0, ← hTt]; exact T.open_target.mem_nhds (T.map_source hT0)
    filter_upwards [this] with a ha
    exact ContinuousAt.comp (T.continuousAt_symm ha) P.continuous.continuousAt
  · filter_upwards [T.open_source.mem_nhds hT0] with X hX
    change T.symm (t X) = X
    rw [← hTt]; exact T.left_inv hX
  · obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (T.open_source.mem_nhds hT0)
    obtain ⟨ε, hε, hn⟩ := h.nb δ hδ
    filter_upwards [Metric.ball_mem_nhds (1 : A) hε] with a ha hK
    obtain ⟨X, hX, hXd, rfl⟩ := hn a hK (by simpa [dist_eq_norm] using ha)
    have : T.symm (t ⟨X, hX⟩) = ⟨X, hX⟩ := by
      rw [← hTt]; exact T.left_inv (hb (by simpa using hXd))
    change exp ((T.symm (t ⟨X, hX⟩) : k) : A) = exp X
    rw [this]

/-- Local sections of `exp` near noncritical points. -/
lemma sec (h : Cpt k K) {X : k} (hX : X ∈ Om k) :
    ∃ U ∈ 𝓝 X, ∃ W ∈ 𝓝 (exp (X : A)), ∃ σ : A → k,
      (∀ a ∈ W, ContinuousAt σ a) ∧ (∀ a ∈ W, a ∈ K → exp (σ a : A) = a) ∧
      ∀ Z ∈ U, exp (Z : A) ∈ W ∧ σ (exp (Z : A)) = Z := by
  obtain ⟨L, hL, hL1, hLc, hLe, hLK⟩ := logk h
  let x : A := X
  let m : A → A := fun a => exp (-x) * a
  have hm : Continuous m := continuous_const.mul continuous_id
  have hmx : m (exp x) = 1 := exp_neg_mul x
  let F : k → k := fun Z => L (m (exp (Z : A)))
  have hexpk : Continuous fun Z : k => exp (Z : A) := exp_cont.comp continuous_subtype_val
  have hFX : F X = 0 := by change L (m (exp x)) = 0; rw [hmx, hL1]
  have hF : HasStrictFDerivAt F ((fderiv ℝ L 1).comp
      ((ContinuousLinearMap.mul ℝ A (exp (-x))).comp
        ((fderiv ℝ exp x).comp k.subtypeL))) X := by
    have h1 := (exp_diff x).comp X k.subtypeL.hasStrictFDerivAt
    have h2 := ((ContinuousLinearMap.mul ℝ A (exp (-x))).hasStrictFDerivAt
      (x := exp x)).comp X h1
    have hL' : HasStrictFDerivAt L (fderiv ℝ L 1) (m (exp x)) := by rw [hmx]; exact hL
    exact hL'.comp X h2
  set D := (fderiv ℝ L 1).comp ((ContinuousLinearMap.mul ℝ A (exp (-x))).comp
        ((fderiv ℝ exp x).comp k.subtypeL)) with hD
  have hmt : Tendsto (fun Z : k => m (exp (Z : A))) (𝓝 X) (𝓝 1) := by
    have := (hm.comp hexpk).tendsto X
    simpa [Function.comp_def, show m (exp (X : A)) = 1 from hmx] using this
  have hFe : ∀ᶠ Z in 𝓝 X, exp (F Z : A) = m (exp (Z : A)) := by
    filter_upwards [hmt.eventually hLK] with Z hZ
    exact hZ (K.mul_mem (h.ex _ (k.neg_mem X.2)) (h.ex _ Z.2))
  have hDi : Function.Injective D := by
    have key : ∀ Y, (D Y : A) = exp (-x) * fderiv ℝ exp x Y := by
      intro Y
      have h1 : HasFDerivAt (fun Z : k => exp (F Z : A))
          ((1 : A →L[ℝ] A).comp (k.subtypeL.comp D)) X := by
        have h2 : HasFDerivAt (exp : A → A) (1 : A →L[ℝ] A) ((F X : k) : A) := by
          rw [hFX]; simpa using (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).hasFDerivAt
        exact h2.comp X ((k.subtypeL.hasFDerivAt).comp X hF.hasFDerivAt)
      have h3 : HasFDerivAt (fun Z : k => m (exp (Z : A)))
          ((ContinuousLinearMap.mul ℝ A (exp (-x))).comp
            ((fderiv ℝ exp x).comp k.subtypeL)) X :=
        ((ContinuousLinearMap.mul ℝ A (exp (-x))).hasFDerivAt).comp X
          ((exp_diff x).hasFDerivAt.comp X k.subtypeL.hasFDerivAt)
      have h4 := h1.unique (h3.congr_of_eventuallyEq hFe)
      simpa using congrArg (fun T : k →L[ℝ] A => T Y) h4
    rw [injective_iff_map_eq_zero]
    intro Y hY
    have h1 := key Y
    rw [hY] at h1
    have h2 : fderiv ℝ exp x Y = 0 := by
      calc _ = exp x * (exp (-x) * fderiv ℝ exp x Y) := by
            rw [← mul_assoc, exp_mul_neg, one_mul]
        _ = 0 := by rw [← h1]; simp
    have hX' : Function.Injective ((fderiv ℝ exp (X : A)).comp k.subtypeL) := hX
    apply hX'
    simpa using h2
  let De : k ≃L[ℝ] k := (LinearEquiv.ofInjectiveEndo D.toLinearMap hDi).toContinuousLinearEquiv
  have hDe : (De : k →L[ℝ] k) = D := by ext; rfl
  rw [← hDe] at hF
  let E := hF.toOpenPartialHomeomorph F
  have hEX : X ∈ E.source := hF.mem_toOpenPartialHomeomorph_source
  have hE : ∀ z, E z = F z := fun _ => rfl
  have h0t : (0 : k) ∈ E.target := by rw [← hFX, ← hE]; exact E.map_source hEX
  have hE0 : E.symm 0 = X := by rw [← hFX, ← hE]; exact E.left_inv hEX
  have hmt' : Tendsto m (𝓝 (exp x)) (𝓝 1) := by simpa [hmx] using hm.tendsto (exp x)
  have hLt : Tendsto (fun a => L (m a)) (𝓝 (exp x)) (𝓝 0) := by
    have := (hL.hasFDerivAt.continuousAt.tendsto).comp hmt'
    rwa [hL1] at this
  have hs : Tendsto (fun a => E.symm (L (m a))) (𝓝 (exp x)) (𝓝 X) := by
    have := (E.continuousAt_symm h0t).tendsto.comp hLt
    rwa [hE0] at this
  have hW : ∀ᶠ a in 𝓝 (exp x), (ContinuousAt (fun a => E.symm (L (m a))) a) ∧
      (a ∈ K → exp (E.symm (L (m a)) : A) = a) := by
    filter_upwards [hmt'.eventually hLc, hmt'.eventually hLK, hLt.eventually (E.open_target.mem_nhds h0t),
      hs.eventually hFe] with a h1 h2 h3 h4
    refine ⟨?_, fun ha => ?_⟩
    · have h5 : ContinuousAt (fun a => L (m a)) a := ContinuousAt.comp (f := m) h1 hm.continuousAt
      exact ContinuousAt.comp (f := fun a => L (m a)) (E.continuousAt_symm h3) h5
    · have h5 : F (E.symm (L (m a))) = L (m a) := E.right_inv h3
      rw [h5, h2 (K.mul_mem (h.ex _ (k.neg_mem X.2)) ha)] at h4
      have h6 := congrArg (fun z => exp x * z) h4
      simp only [m, ← mul_assoc, exp_mul_neg, one_mul] at h6
      exact h6.symm
  refine ⟨{Z | Z ∈ E.source} ∩ (fun Z : k => exp (Z : A)) ⁻¹' _,
    inter_mem (E.open_source.mem_nhds hEX) (hexpk.continuousAt.preimage_mem_nhds hW),
    _, hW, fun a => E.symm (L (m a)), fun a ha => ha.1, fun a ha => ha.2, fun Z hZ => ⟨hZ.2, ?_⟩⟩
  exact E.left_inv hZ.1

/-- The exponential map on noncritical points. -/
def pmap (h : Cpt k K) : Om k → K := fun X => ⟨exp ((X : k) : A), h.ex _ (X : k).2⟩

lemma pmap_cont (h : Cpt k K) : Continuous (pmap h) :=
  (exp_cont.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

lemma pmap_loc (h : Cpt k K) : IsLocalHomeomorph (pmap h) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  have hop : IsOpenMap (pmap h) := by
    rw [isOpenMap_iff_nhds_le]
    intro X
    obtain ⟨U, hU, W, hW, σ, hc, he, hl⟩ := sec h X.2
    have hXU := hl X (mem_of_mem_nhds hU)
    have hWK : ∀ᶠ a : K in 𝓝 (pmap h X), (a : A) ∈ W :=
      (continuous_subtype_val.tendsto (pmap h X)).eventually hW
    have ht : Tendsto (fun a : K => σ a) (𝓝 (pmap h X)) (𝓝 (X : k)) := by
      have h1 : Tendsto σ (𝓝 (exp ((X : k) : A))) (𝓝 (X : k)) := by
        have := (hc _ hXU.1).tendsto
        rwa [hXU.2] at this
      exact h1.comp (continuous_subtype_val.tendsto (pmap h X))
    intro S hS
    rw [mem_map] at hS
    obtain ⟨S', hS', hsub⟩ := mem_nhds_subtype _ _ _ |>.1 hS
    filter_upwards [hWK, ht.eventually hS', ht.eventually (Om_open.mem_nhds X.2)] with a h1 h2 h3
    have h4 : (⟨σ a, h3⟩ : Om k) ∈ pmap h ⁻¹' S := hsub h2
    have h5 : pmap h ⟨σ a, h3⟩ = a := Subtype.ext (he a h1 a.2)
    rwa [mem_preimage, h5] at h4
  intro X
  obtain ⟨U, hU, W, hW, σ, hc, he, hl⟩ := sec h X.2
  obtain ⟨U', hU'U, hU'o, hXU'⟩ := mem_nhds_iff.1
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hU : ((↑) : Om k → k) ⁻¹' U ∈ 𝓝 X)
  refine ⟨U', hU'o.mem_nhds hXU', ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((pmap_cont h).comp continuous_subtype_val) ?_ (hop.restrict hU'o)
  rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
  have h1 : exp ((a : k) : A) = exp ((b : k) : A) := congrArg Subtype.val hab
  have h2 := (hl a (hU'U ha)).2
  rw [h1, (hl b (hU'U hb)).2] at h2
  exact Subtype.ext (Subtype.ext h2.symm)
end Pi2
end
end

/-! ### Part: Path -/
section
open Set Filter Topology NormedSpace

noncomputable section
namespace Pi2

/-- Norms of logarithms avoid an arithmetic progression. -/
lemma gap_end {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [FiniteDimensional ℝ V] (a₀ : End V) : ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧
      ∀ᶠ a in 𝓝 a₀, ∀ X : End V, star X = -X → exp X = a → ∀ n : ℕ, ‖X‖ ≠ θ + 2 * Real.pi * n := by
  let T : End V → End V := fun a => a + star a
  have hfin : {μ : ℝ | Module.End.HasEigenvalue (T a₀).toLinearMap μ}.Finite :=
    Module.End.finite_hasEigenvalue _
  have hinf : ((fun θ : ℝ => 2 * Real.cos θ) '' Ioo 0 Real.pi).Infinite := by
    refine Set.Infinite.image ?_ (Ioo_infinite Real.pi_pos)
    intro x hx y hy hxy
    exact Real.injOn_cos (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) (by simpa using hxy)
  obtain ⟨_, ⟨θ, hθ, rfl⟩, hn⟩ := hinf.exists_notMem_finite hfin
  refine ⟨θ, hθ.1, hθ.2, ?_⟩
  have hc : Continuous fun a : End V => T a - (2 * Real.cos θ) • (1 : End V) := by
    have : Continuous T := continuous_id.add continuous_star
    exact this.sub continuous_const
  have hi : Function.Injective (T a₀ - (2 * Real.cos θ) • (1 : End V)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    exact hn (Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 hv), hv0⟩))
  filter_upwards [(ContinuousLinearMap.isOpen_injective.preimage hc).mem_nhds hi] with a ha X hs hX n hnX
  have h0 : X ≠ 0 := by
    intro h; rw [h, norm_zero] at hnX
    have h1 := Real.pi_pos; have h2 := hθ.1
    have h3 : 0 ≤ 2 * Real.pi * n := by positivity
    linarith
  obtain ⟨v, hv0, hv⟩ := gap_vec hs h0
  have hcos : Real.cos ‖X‖ = Real.cos θ := by
    rw [hnX, show θ + 2 * Real.pi * n = θ + n * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
  rw [hX, hcos] at hv
  refine hv0 ((injective_iff_map_eq_zero _).1 ha v ?_)
  change a v + star a v - (2 * Real.cos θ) • v = 0
  rw [hv, sub_self]

/-- Connectedness of `[0,1]` in the form used below. -/
lemma icc_ind (Q : ℝ → Prop) (h0 : Q 0) (h : ∀ T ∈ Icc (0:ℝ) 1, ∃ ε > 0, ∀ t ∈ Icc (0:ℝ) 1,
    ∀ u ∈ Icc (0:ℝ) 1, |t - T| < ε → |u - T| < ε → t ≤ u → Q t → Q u) : Q 1 := by
  let S := {t | t ∈ Icc (0:ℝ) 1 ∧ Q t}
  have hne : S.Nonempty := ⟨0, by simp, h0⟩
  have hb : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  have hT : sSup S ∈ Icc (0:ℝ) 1 := ⟨le_csSup hb ⟨by simp, h0⟩, csSup_le hne fun t ht => ht.1.2⟩
  obtain ⟨ε, hε, hh⟩ := h _ hT
  obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup S) hε)
  have htT := le_csSup hb ht
  let u := min 1 (sSup S + ε / 2)
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (by linarith [hT.1]), min_le_left _ _⟩
  have huT : sSup S ≤ u := le_min hT.2 (by linarith)
  have hQu : Q u := hh t ht.1 u hu (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith [min_le_right 1 (sSup S + ε / 2)]) (htT.trans huT) ht.2
  have h1 : u ≤ sSup S := le_csSup hb ⟨hu, hQu⟩
  have : u = 1 := by
    rcases min_choice 1 (sSup S + ε / 2) with h2 | h2
    · exact h2
    · change u = _ at h2; linarith
  rwa [this] at hQu

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [FiniteDimensional ℝ A] {k : Submodule ℝ A} {K : Submonoid A}

/-- Norms of logarithms of elements of `K` locally avoid an arithmetic progression. -/
def Gap (k : Submodule ℝ A) (K : Submonoid A) : Prop :=
  ∀ a₀ ∈ K, ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧
      ∀ᶠ a in 𝓝 a₀, ∀ X ∈ k, exp X = a → ∀ n : ℕ, ‖X‖ ≠ θ + 2 * Real.pi * n

structure IsLift (g : ℝ → A) (X₀ : k) (t : ℝ) (Γ : ℝ → k) : Prop where
  cont : ContinuousOn Γ (Icc 0 t)
  zero : Γ 0 = X₀
  lift : ∀ s ∈ Icc 0 t, exp (Γ s : A) = g s

lemma IsLift.mono {g : ℝ → A} {X₀ : k} {t u : ℝ} {Γ : ℝ → k} (h : IsLift g X₀ t Γ) (hu : u ≤ t) :
    IsLift g X₀ u Γ :=
  ⟨h.cont.mono (Icc_subset_Icc_right hu), h.zero, fun s hs => h.lift s ⟨hs.1, hs.2.trans hu⟩⟩

lemma lift_bound (hG : Gap k K) {g : ℝ → A} (hg : Continuous g) (hgK : ∀ t, g t ∈ K) (X₀ : k) :
    ∃ R, ∀ s ∈ Icc (0:ℝ) 1, ∀ Γ : ℝ → k, IsLift g X₀ s Γ → ‖Γ s‖ ≤ R := by
  let Q : ℝ → Prop := fun t => ∃ R, ∀ s ∈ Icc (0:ℝ) t, ∀ Γ : ℝ → k, IsLift g X₀ s Γ → ‖Γ s‖ ≤ R
  refine icc_ind Q ⟨‖X₀‖, fun s hs Γ hΓ => ?_⟩ fun T hT => ?_
  · have : s = 0 := le_antisymm hs.2 hs.1
    rw [this, hΓ.zero]
  obtain ⟨θ, hθ, hθπ, hev⟩ := hG (g T) (hgK T)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hg.continuousAt.preimage_mem_nhds hev)
  refine ⟨ε, hε, fun t ht u hu htT huT htu ⟨R, hR⟩ => ⟨R + 3 * Real.pi, fun s hs Γ hΓ => ?_⟩⟩
  have hπ := Real.pi_pos
  rcases le_total s t with hst | hst
  · linarith [hR s ⟨hs.1, hst⟩ Γ hΓ]
  have h1 := hR t ⟨ht.1, le_rfl⟩ Γ (hΓ.mono hst)
  let n := ⌈‖Γ t‖ / (2 * Real.pi)⌉₊
  have hn1 : ‖Γ t‖ ≤ 2 * Real.pi * n := by
    have := Nat.le_ceil (‖Γ t‖ / (2 * Real.pi))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hn2 : 2 * Real.pi * n ≤ ‖Γ t‖ + 2 * Real.pi := by
    have := Nat.ceil_lt_add_one (div_nonneg (norm_nonneg (Γ t)) (by positivity : 0 ≤ 2 * Real.pi))
    have h2 : 2 * Real.pi * n ≤ 2 * Real.pi * (‖Γ t‖ / (2 * Real.pi) + 1) := by gcongr
    have h3 : 2 * Real.pi * (‖Γ t‖ / (2 * Real.pi) + 1) = ‖Γ t‖ + 2 * Real.pi := by field_simp
    linarith
  have hlt : ‖Γ s‖ < θ + 2 * Real.pi * n := by
    by_contra hc
    push Not at hc
    have hcont : ContinuousOn (fun r => ‖Γ r‖) (Icc t s) :=
      (hΓ.cont.mono (Icc_subset_Icc_left ht.1)).norm
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc hst hcont
      (show θ + 2 * Real.pi * n ∈ Icc ‖Γ t‖ ‖Γ s‖ from ⟨by linarith, hc⟩)
    have hrT : r ∈ Metric.ball T ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      rw [abs_lt] at htT huT
      constructor <;> linarith [hr.1, hr.2, hs.2]
    exact hball hrT (Γ r) (Γ r).2 (hΓ.lift r ⟨ht.1.trans hr.1, hr.2⟩) n hre
  linarith

/-- Path lifting for `exp`, away from critical values. -/
lemma path_lift (h : Cpt k K) (hG : Gap k K) {g : ℝ → A} (hg : Continuous g) (hgK : ∀ t, g t ∈ K)
    (hO : ∀ t ∈ Icc (0:ℝ) 1, ∀ X : k, exp (X : A) = g t → X ∈ Om k) (X₀ : k)
    (h0 : exp (X₀ : A) = g 0) : ∃ Γ, IsLift g X₀ 1 Γ := by
  obtain ⟨R, hR⟩ := lift_bound hG hg hgK X₀
  let S := {t | t ∈ Icc (0:ℝ) 1 ∧ ∃ Γ, IsLift g X₀ t Γ}
  have h0S : (0:ℝ) ∈ S := by
    refine ⟨by simp, fun _ => X₀, continuousOn_const, rfl, fun s hs => ?_⟩
    rw [show s = 0 from le_antisymm hs.2 hs.1, h0]
  have hb : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
  set T := sSup S with hTdef
  have hT : T ∈ Icc (0:ℝ) 1 := ⟨le_csSup hb h0S, csSup_le ⟨0, h0S⟩ fun t ht => ht.1.2⟩
  obtain ⟨τ, -, hτ, hτS⟩ := exists_seq_tendsto_sSup ⟨0, h0S⟩ hb
  choose hτI Γ hΓ using hτS
  have hmem : ∀ n, Γ n (τ n) ∈ Metric.closedBall (0:k) R := fun n => by
    simpa using hR _ (hτI n) _ (hΓ n)
  obtain ⟨X, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0:k) R).tendsto_subseq hmem
  have hτφ : Tendsto (fun n => τ (φ n)) atTop (𝓝 T) := hτ.comp hφ.tendsto_atTop
  have hXg : exp (X : A) = g T := by
    have h1 : Tendsto (fun n => exp ((Γ (φ n) (τ (φ n)) : k) : A)) atTop (𝓝 (exp (X : A))) :=
      ((exp_cont.comp continuous_subtype_val).tendsto X).comp hlim
    have h2 : Tendsto (fun n => g (τ (φ n))) atTop (𝓝 (g T)) := (hg.tendsto T).comp hτφ
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    exact ((hΓ (φ n)).lift _ ⟨(hτI _).1, le_rfl⟩).symm
  obtain ⟨U, hU, W, hW, σ, hc, he, hl⟩ := sec h (hO T hT X hXg)
  rw [hXg] at hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hg.continuousAt.preimage_mem_nhds hW)
  obtain ⟨n, hnU, hnε⟩ := ((hlim.eventually hU).and
    (hτφ.eventually (Metric.ball_mem_nhds T hε))).exists
  set t := τ (φ n) with ht
  set G := Γ (φ n) with hGd
  have hGl : IsLift g X₀ t G := hΓ (φ n)
  have htI : t ∈ Icc (0:ℝ) 1 := hτI (φ n)
  have htT : t ≤ T := le_csSup hb ⟨htI, G, hGl⟩
  change dist t T < ε at hnε
  rw [Real.dist_eq, abs_lt] at hnε
  let u := min 1 (T + ε / 2)
  have huT : T ≤ u := le_min hT.2 (by linarith)
  have hu2 : u ≤ T + ε / 2 := min_le_right _ _
  have hW' : ∀ s ∈ Icc t u, g s ∈ W := fun s hs => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hjoin : G t = σ (g t) := by
    have := (hl _ hnU).2
    have h3 : exp (G t : A) = g t := hGl.lift t ⟨htI.1, le_rfl⟩
    change σ (exp (G t : A)) = G t at this
    rw [h3] at this; exact this.symm
  let H : ℝ → k := fun s => if s ≤ t then G s else σ (g s)
  have hH2 : ∀ s ∈ Icc t u, H s = σ (g s) := by
    intro s hs
    by_cases hst : s ≤ t
    · have : s = t := le_antisymm hst hs.1
      simp only [H, this, le_refl, if_true, hjoin]
    · simp only [H, hst, if_false]
  have hH1 : ∀ s ∈ Icc 0 t, H s = G s := fun s hs => by simp only [H, hs.2, if_true]
  have hHl : IsLift g X₀ u H := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← Icc_union_Icc_eq_Icc htI.1 (htT.trans huT)]
      refine ContinuousOn.union_of_isClosed (hGl.cont.congr hH1) ?_ isClosed_Icc isClosed_Icc
      refine ContinuousOn.congr (fun s hs => ?_) hH2
      exact (ContinuousAt.comp (hc _ (hW' s hs)) hg.continuousAt).continuousWithinAt
    · rw [hH1 0 ⟨le_rfl, htI.1⟩, hGl.zero]
    · intro s hs
      rcases le_total s t with hst | hst
      · rw [hH1 s ⟨hs.1, hst⟩]; exact hGl.lift s ⟨hs.1, hst⟩
      · rw [hH2 s ⟨hst, hs.2⟩]; exact he _ (hW' s ⟨hst, hs.2⟩) (hgK s)
  have huI : u ∈ Icc (0:ℝ) 1 := ⟨hT.1.trans huT, min_le_left _ _⟩
  have h1 : u ≤ T := le_csSup hb ⟨huI, H, hHl⟩
  have : u = 1 := by
    rcases min_choice 1 (T + ε / 2) with h2 | h2
    · exact h2
    · change u = _ at h2; linarith
  exact ⟨H, this ▸ hHl⟩
end Pi2
end
end

/-! ### Part: Sq -/
section
open Set Filter Topology NormedSpace unitInterval

noncomputable section
namespace Pi2

/-- The boundary of the square. -/
def bd : Set (I × I) := {z | z.1 = 0 ∨ z.1 = 1 ∨ z.2 = 0 ∨ z.2 = 1}

/-- Maps constant on the boundary of the square. -/
def Lp {Y : Type*} [TopologicalSpace Y] (f : C(I × I, Y)) : Prop := ∃ c, ∀ z ∈ bd, f z = c

/-- Homotopy through maps that are constant on the boundary. -/
def Ho {Y : Type*} [TopologicalSpace Y] (f g : C(I × I, Y)) : Prop := f.HomotopicWith g Lp

lemma Ho.trans {Y : Type*} [TopologicalSpace Y] {f g h : C(I × I, Y)} (h1 : Ho f g) (h2 : Ho g h) :
    Ho f h := ContinuousMap.HomotopicWith.trans h1 h2

lemma Ho.symm {Y : Type*} [TopologicalSpace Y] {f g : C(I × I, Y)} (h1 : Ho f g) :
    Ho g f := ContinuousMap.HomotopicWith.symm h1

lemma Ho.mk {Y : Type*} [TopologicalSpace Y] {f g : C(I × I, Y)} (H : I × (I × I) → Y)
    (hH : Continuous H) (h0 : ∀ z, H (0, z) = f z) (h1 : ∀ z, H (1, z) = g z)
    (hb : ∀ t, ∃ c, ∀ z ∈ bd, H (t, z) = c) : Ho f g :=
  ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := h0, map_one_left := h1, prop' := hb }⟩

lemma Ho.map {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f g : C(I × I, Y)}
    (φ : C(Y, Z)) (h : Ho f g) : Ho (φ.comp f) (φ.comp g) := by
  obtain ⟨H⟩ := h
  refine Ho.mk (fun p => φ (H p)) (φ.continuous.comp H.continuous) (fun z => by simp) (fun z => by simp)
    fun t => ?_
  obtain ⟨c, hc⟩ := H.prop t
  exact ⟨φ c, fun z hz => congrArg φ (hc z hz)⟩

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [FiniteDimensional ℝ A] {k : Submodule ℝ A} {K : Submonoid A}

/-- The exponential map into `K`. -/
def ek (h : Cpt k K) : C(k, K) :=
  ⟨fun X => ⟨exp (X : A), h.ex _ X.2⟩, (exp_cont.comp continuous_subtype_val).subtype_mk _⟩

lemma sq_lift (h : Cpt k K) (hG : Gap k K) (g : C(I × I, K)) (v : k)
    (hb : ∀ z ∈ bd, g z = ek h v) (hO : ∀ z, ∀ X : k, ek h X = g z → X ∈ Om k) :
    ∃ X : C(I × I, k), (∀ z, ek h (X z) = g z) ∧ ∀ z ∈ bd, X z = v := by
  have hp : ∀ y : I, ∃ Γ, IsLift (fun t => (g (projIcc 0 1 zero_le_one t, y) : A)) v 1 Γ := by
    intro y
    refine path_lift h hG ?_ (fun t => (g _).2) (fun t ht X hX => hO _ X (Subtype.ext hX)) v ?_
    · exact continuous_subtype_val.comp (g.continuous.comp (continuous_projIcc.prodMk continuous_const))
    · rw [hb _ (Or.inl (by simp))]; rfl
  choose Γ hΓ using hp
  have hl : ∀ z : I × I, ek h (Γ z.2 z.1) = g z := by
    rintro ⟨x, y⟩
    apply Subtype.ext
    have := (hΓ y).lift x x.2
    change exp ((Γ y x : k) : A) = (g (x, y) : A)
    simpa using this
  let G : I × I → Om k := fun z => ⟨Γ z.2 z.1, hO z _ (hl z)⟩
  have hpG : pmap h ∘ G = g := funext hl
  have hc : Continuous G := by
    refine (pmap_loc h).continuous_lift (T2Space.isSeparatedMap _) g hpG ?_ ?_
    · have : (fun y : I => G (0, y)) = fun _ => G (0, 0) := by
        funext y; apply Subtype.ext
        change Γ y ((0 : I) : ℝ) = Γ 0 ((0 : I) : ℝ)
        rw [Icc.coe_zero, (hΓ y).zero, (hΓ 0).zero]
      change Continuous fun y : I => G (0, y)
      rw [this]; exact continuous_const
    · intro y
      refine Continuous.subtype_mk ?_ _
      exact (continuousOn_iff_continuous_restrict.1 (hΓ y).cont)
  have hG0 : ∀ y, (G (0, y) : k) = v := fun y => by
    change Γ y ((0 : I) : ℝ) = v
    rw [Icc.coe_zero, (hΓ y).zero]
  have hcon : ∀ (q : I → I × I), Continuous q → (∀ t, q t ∈ bd) → ∀ s t, G (q s) = G (q t) := by
    intro q hq hqb s t
    refine (T2Space.isSeparatedMap (pmap h)).const_of_comp (pmap_loc h).isLocallyInjective
      (hc.comp hq) (fun a b => ?_) s t
    have e : ∀ z, pmap h (G z) = g z := hl
    change pmap h (G (q a)) = pmap h (G (q b))
    rw [e, e, hb _ (hqb a), hb _ (hqb b)]
  have hh : ∀ y, y = 0 ∨ y = 1 → ∀ x, (G (x, y) : k) = v := by
    intro y hy x
    rw [hcon (fun t => (t, y)) (by fun_prop) (fun t => Or.inr (Or.inr hy)) x 0, hG0]
  refine ⟨⟨fun z => G z, continuous_subtype_val.comp hc⟩, hl, ?_⟩
  rintro ⟨x, y⟩ hz
  change (G (x, y) : k) = v
  rcases hz with hx | hx | hy
  · change x = 0 at hx; rw [hx, hG0]
  · change x = 1 at hx
    rw [hx, hcon (fun t => (1, t)) (by fun_prop) (fun t => Or.inr (Or.inl rfl)) y 0]
    exact hh 0 (Or.inl rfl) 1
  · exact hh y hy x

/-- A map with a logarithm is contractible. -/
lemma contract (h : Cpt k K) (X : C(I × I, k)) (hX : Lp X) : Ho ((ek h).comp X) (.const _ 1) := by
  obtain ⟨v, hv⟩ := hX
  refine Ho.mk (fun p => ek h ((1 - (p.1 : ℝ)) • X p.2)) (by fun_prop) (fun z => by simp)
    (fun z => ?_) fun t => ⟨ek h ((1 - (t : ℝ)) • v), fun z hz => by simp only [hv z hz]⟩
  apply Subtype.ext
  simp [ek]
end Pi2
end
end

/-! ### Part: Approx -/
section
open Set Filter Topology NormedSpace unitInterval

noncomputable section
namespace Pi2
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A] [FiniteDimensional ℝ A] {k : Submodule ℝ A} {K : Submonoid A}

lemma norm_le_one (h : Cpt k K) {a : A} (ha : a ∈ K) : ‖a‖ ≤ 1 := by
  have h1 : ‖(1 : A)‖ ≤ 1 := by
    have h2 : ‖(1:A)‖ * ‖(1:A)‖ = ‖(1:A)‖ := by rw [← CStarRing.norm_star_mul_self]; simp
    nlinarith [norm_nonneg (1:A)]
  have h3 : ‖a‖ * ‖a‖ = ‖(1:A)‖ := by rw [← CStarRing.norm_star_mul_self, h.uni a ha]
  nlinarith [norm_nonneg a]

/-- A uniform radius for the logarithm. -/
lemma logr (h : Cpt k K) : ∃ L : A → k, L 1 = 0 ∧ (∃ C U, U ∈ 𝓝 (1 : A) ∧ LipschitzOnWith C L U) ∧
    ∃ ρ > 0, ∀ a : A, ‖a - 1‖ < ρ → ContinuousAt L a ∧ (a ∈ K → exp (L a : A) = a) := by
  obtain ⟨L, hL, hL1, hLc, -, hLK⟩ := logk h
  obtain ⟨C, U, hU, hC⟩ := hL.exists_lipschitzOnWith
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 (hLc.and hLK)
  exact ⟨L, hL1, ⟨C, U, hU, hC⟩, ρ, hρ, fun a ha => hb (by simpa [dist_eq_norm] using ha)⟩

lemma diff_le (h : Cpt k K) {a b : A} (ha : a ∈ K) : ‖star a * b - 1‖ ≤ ‖b - a‖ := by
  have : star a * b - 1 = star a * (b - a) := by rw [mul_sub, h.uni a ha]
  rw [this]
  calc _ ≤ ‖star a‖ * ‖b - a‖ := norm_mul_le _ _
    _ ≤ 1 * ‖b - a‖ := by gcongr; exact norm_le_one h (h.inv a ha)
    _ = _ := one_mul _

/-- Close loops are homotopic. -/
lemma close_ho (h : Cpt k K) : ∃ ρ > 0, ∀ f g : C(I × I, K), Lp f → Lp g →
    (∀ z, ‖(g z : A) - f z‖ < ρ) → Ho f g := by
  obtain ⟨L, hL1, -, ρ, hρ, hr⟩ := logr h
  refine ⟨ρ, hρ, fun f g ⟨c, hc⟩ ⟨d, hd⟩ hfg => ?_⟩
  have hz : ∀ z, ‖star (f z : A) * g z - 1‖ < ρ := fun z =>
    (diff_le h (f z).2).trans_lt (hfg z)
  have hcs : Continuous (star : A → A) := by
    exact continuous_star
  have hX : Continuous fun z => L (star (f z : A) * g z) := by
    rw [continuous_iff_continuousAt]
    intro z
    exact ContinuousAt.comp (f := fun z => star (f z : A) * g z) (hr _ (hz z)).1
      (((hcs.comp (continuous_subtype_val.comp f.continuous)).mul
        (continuous_subtype_val.comp g.continuous)).continuousAt)
  refine Ho.mk (fun p => f p.2 * ek h ((p.1 : ℝ) • L (star (f p.2 : A) * g p.2))) ?_ (fun z => ?_)
    (fun z => ?_) fun t => ⟨c * ek h ((t : ℝ) • L (star (c : A) * d)), fun z hz => ?_⟩
  · have := hX.comp (continuous_snd (X := I) (Y := I × I))
    exact (f.continuous.comp continuous_snd).mul ((ek h).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).smul this))
  · apply Subtype.ext; simp [ek]
  · apply Subtype.ext
    have h1 := (hr _ (hz z)).2 (K.mul_mem (h.inv _ (f z).2) (g z).2)
    change (f z : A) * exp ((((1 : I) : ℝ) • L (star (f z : A) * g z) : k) : A) = g z
    rw [Icc.coe_one, one_smul, h1, ← mul_assoc, h.uni' _ (f z).2, one_mul]
  · simp only [hc z hz, hd z hz]

/-- The ordered product `∏ exp (ψ_n(x) μ_n(y))`. -/
def ψ (N n : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (N * x - n))

def RR (N : ℕ) (μ : ℕ → C(I, k)) : ℕ → I × I → A
  | 0, _ => 1
  | n + 1, z => RR N μ n z * exp ((ψ N n z.1 • μ n z.2 : k) : A)

lemma ψ_cont (N n : ℕ) : Continuous (ψ N n) := by unfold ψ; fun_prop

lemma RR_cont (N n : ℕ) : Continuous fun p : (ℕ → C(I, k)) × (I × I) => (RR N p.1 n p.2 : A) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine ih.mul (exp_cont.comp (continuous_subtype_val.comp ?_))
    refine ((ψ_cont N n).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).smul ?_
    exact ContinuousEval.continuous_eval.comp
      (((continuous_apply n).comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))

lemma RR_mem (h : Cpt k K) (N : ℕ) (μ : ℕ → C(I, k)) (n : ℕ) (z : I × I) : (RR N μ n z : A) ∈ K := by
  induction n with
  | zero => exact K.one_mem
  | succ n ih => exact K.mul_mem ih (h.ex _ (Subtype.mem _))

lemma RR_one (N : ℕ) (μ : ℕ → C(I, k)) (n : ℕ) (z : I × I) (hz : z.1 = 0 ∨ ∀ n, μ n z.2 = 0) :
    (RR N μ n z : A) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RR, ih, one_mul]
    have : ψ N n z.1 • μ n z.2 = 0 := by
      rcases hz with hz | hz
      · have : ψ N n z.1 = 0 := by
          have hn : (0:ℝ) ≤ n := n.cast_nonneg
          simp only [hz, ψ, Icc.coe_zero, mul_zero, zero_sub]
          rw [max_eq_left]; exact (min_le_right _ _).trans (by linarith)
        rw [this, zero_smul]
      · rw [hz, smul_zero]
    rw [this]; simp

lemma locLip_smul {X : Type*} [PseudoMetricSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : X → ℝ} {w : X → E} (hu : LocallyLipschitz u) (hw : LocallyLipschitz w) :
    LocallyLipschitz fun x => u x • w x :=
  (contDiff_smul (𝕜 := ℝ) (n := 1) (F := E)).locallyLipschitz.comp (hu.prodMk hw)

lemma locLip_mul {X : Type*} [PseudoMetricSpace X]
    {u w : X → A} (hu : LocallyLipschitz u) (hw : LocallyLipschitz w) :
    LocallyLipschitz fun x => u x * w x :=
  (contDiff_mul (𝕜 := ℝ) (n := 1) (𝔸 := A)).locallyLipschitz.comp (hu.prodMk hw)

lemma locLip_exp {X : Type*} [PseudoMetricSpace X] {u : X → k} (hu : LocallyLipschitz u) :
    LocallyLipschitz fun x => exp (u x : A) :=
  ((exp_contDiff (n := 1)).locallyLipschitz.comp k.subtypeL.lipschitz.locallyLipschitz).comp hu

lemma locLip_fst : LocallyLipschitz fun z : I × I => (z.1 : ℝ) :=
  (LipschitzWith.subtype_val _).locallyLipschitz.comp LipschitzWith.prod_fst.locallyLipschitz

lemma locLip_snd : LocallyLipschitz fun z : I × I => z.2 := LipschitzWith.prod_snd.locallyLipschitz

lemma ψ_lip (N n : ℕ) : LocallyLipschitz (ψ N n) := by
  have h1 : LocallyLipschitz fun x : ℝ => (N : ℝ) * x - n := by
    have : ContDiff ℝ 1 fun x : ℝ => (N : ℝ) * x - n := by fun_prop
    exact this.locallyLipschitz
  have h2 := (LocallyLipschitz.const (1:ℝ)).min h1
  exact (LocallyLipschitz.const (0:ℝ)).max h2

lemma RR_lip (N : ℕ) (μ : ℕ → C(I, k)) (hμ : ∀ n, LocallyLipschitz (μ n)) (n : ℕ) :
    LocallyLipschitz (RR N μ n : I × I → A) := by
  induction n with
  | zero => exact LocallyLipschitz.const _
  | succ n ih =>
    exact locLip_mul ih (locLip_exp (locLip_smul ((ψ_lip N n).comp locLip_fst)
      ((hμ n).comp locLip_snd)))

lemma bern_lip (n : ℕ) (μ : C(I, k)) : LocallyLipschitz (bernsteinApproximation n μ) := by
  have h1 : ∀ j : Fin (n + 1), LocallyLipschitz fun y : I => bernstein n j y • μ (bernstein.z j) := by
    intro j
    refine locLip_smul ?_ (LocallyLipschitz.const _)
    have h2 : ContDiff ℝ 1 fun x : ℝ => (bernsteinPolynomial ℝ n j).eval x := by
      simpa [Polynomial.coe_aeval_eq_eval] using
        Polynomial.contDiff_aeval (𝕜 := ℝ) (bernsteinPolynomial ℝ n j) 1
    exact h2.locallyLipschitz.comp (LipschitzWith.subtype_val _).locallyLipschitz
  have h3 : (bernsteinApproximation n μ : I → k) =
      fun y => ∑ j : Fin (n + 1), bernstein n j y • μ (bernstein.z j) := by
    funext y; rw [bernsteinApproximation.apply]
  rw [h3]
  have : ∀ s : Finset (Fin (n + 1)), LocallyLipschitz fun y : I =>
      ∑ j ∈ s, bernstein n j y • μ (bernstein.z j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using LocallyLipschitz.const (0 : k)
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h1 a).add ih
  exact this _
end Pi2
end
end

/-! ### Part: Approx2 -/
section
open Set Filter Topology NormedSpace unitInterval

noncomputable section
namespace Pi2
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A] [FiniteDimensional ℝ A] {k : Submodule ℝ A} {K : Submonoid A}

def qq (N i : ℕ) : I := projIcc 0 1 zero_le_one ((i : ℝ) / N)

lemma exp_small (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ X : k, ‖X‖ < δ → ‖exp (X : A) - 1‖ < ε := by
  have h1 : ContinuousAt (fun X : k => exp (X : A)) 0 :=
    (exp_cont.comp continuous_subtype_val).continuousAt
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 h1 ε hε
  exact ⟨δ, hδ, fun X hX => by simpa [dist_eq_norm] using hb (by simpa using hX)⟩

lemma ψ_abs (N n : ℕ) (x : ℝ) : |ψ N n x| ≤ 1 := by
  rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _)

/-- Every loop can be replaced by a locally Lipschitz loop. -/
theorem approx (h : Cpt k K) (f : C(I × I, K)) (hf : ∀ z ∈ bd, f z = 1) :
    ∃ g : C(I × I, K), Ho f g ∧ (∀ z ∈ bd, g z = 1) ∧ LocallyLipschitz fun z => (g z : A) := by
  obtain ⟨ρ₀, hρ₀, hclose⟩ := close_ho h
  obtain ⟨L, hL1, ⟨C, U, hU, hC⟩, ρ, hρ, hr⟩ := logr h
  obtain ⟨δ₁, hδ₁, hexp⟩ := exp_small (k := k) (ρ₀ / 4) (by linarith)
  have hLc : ContinuousAt L 1 := (hr 1 (by simpa using hρ)).1
  obtain ⟨δ₂, hδ₂, hLs⟩ : ∃ δ > 0, ∀ a : A, ‖a - 1‖ < δ → ‖L a‖ < δ₁ := by
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 hLc δ₁ hδ₁
    exact ⟨δ, hδ, fun a ha => by simpa [hL1] using hb (by simpa [dist_eq_norm] using ha)⟩
  obtain ⟨δ₃, hδ₃, hUb⟩ := Metric.mem_nhds_iff.1 hU
  let η := min ρ (min δ₂ (ρ₀ / 4))
  have hη : 0 < η := lt_min hρ (lt_min hδ₂ (by linarith))
  have hfA : Continuous fun z => (f z : A) := continuous_subtype_val.comp f.continuous
  obtain ⟨ω, hω, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hfA) η hη
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hω
  let M := N + 1
  have hM0 : (0:ℝ) < M := by positivity
  have hM : 1 / (M:ℝ) < ω := by simpa [M] using hN
  have hstep : ∀ (x x' y : I), |(x:ℝ) - x'| < ω → ‖(f (x, y) : A) - f (x', y)‖ < η := by
    intro x x' y hx
    have := huc (a := (x, y)) (b := (x', y)) (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]; exact hx)
    rwa [dist_eq_norm] at this
  have hqq : ∀ i, |((qq M (i+1) : I) : ℝ) - qq M i| < ω := by
    intro i
    refine lt_of_le_of_lt ?_ hM
    have h1 := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul ((i+1 : ℕ) / M) (i / M)
    rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq] at h1
    have h2 : (((i+1 : ℕ) : ℝ) / M) - i / M = 1 / M := by push_cast; ring
    rw [h2, abs_of_pos (by positivity : 0 < 1 / (M:ℝ))] at h1
    simpa [qq] using h1
  have hnear : ∀ i y, ‖star (f (qq M i, y) : A) * f (qq M (i+1), y) - 1‖ < η := fun i y =>
    (diff_le h (f _).2).trans_lt (hstep _ _ _ (hqq i))
  let μ : ℕ → C(I, k) := fun i => ⟨fun y => L (star (f (qq M i, y) : A) * f (qq M (i+1), y)), by
    rw [continuous_iff_continuousAt]
    intro y
    refine ContinuousAt.comp (f := fun y => star (f (qq M i, y) : A) * f (qq M (i+1), y))
      (hr _ ((hnear i y).trans_le (min_le_left _ _))).1 ?_
    exact ((continuous_star.comp (hfA.comp (by fun_prop))).mul (hfA.comp (by fun_prop))).continuousAt⟩
  have hμe : ∀ i y, (f (qq M i, y) : A) * exp (μ i y : A) = f (qq M (i+1), y) := by
    intro i y
    have h1 := (hr _ ((hnear i y).trans_le (min_le_left _ _))).2
      (K.mul_mem (h.inv _ (f (qq M i, y)).2) (f (qq M (i+1), y)).2)
    change (f (qq M i, y) : A) * exp ((L (star (f (qq M i, y) : A) * f (qq M (i+1), y)) : k) : A) = _
    rw [h1, ← mul_assoc, h.uni' _ (f _).2, one_mul]
  have hμs : ∀ i y, ‖μ i y‖ < δ₁ := fun i y =>
    hLs _ ((hnear i y).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hμ0 : ∀ i y, (y = 0 ∨ y = 1) → μ i y = 0 := by
    intro i y hy
    have h1 : ∀ x, (f (x, y) : A) = 1 := fun x => by rw [hf _ (Or.inr (Or.inr hy))]; rfl
    change L (star (f (qq M i, y) : A) * f (qq M (i+1), y)) = 0
    rw [h1, h1, star_one, one_mul, hL1]
  -- the grid product is close to `f`
  have hinv : ∀ n, n ≤ M → ∀ x y : I,
      (((n:ℝ) / M ≤ x) → (RR M μ n (x, y) : A) = f (qq M n, y)) ∧
      ‖(RR M μ n (x, y) : A) - f (min x (qq M n), y)‖ < ρ₀ / 2 := by
    intro n
    induction n with
    | zero =>
      intro _ x y
      have h0 : qq M 0 = 0 := by simp [qq]
      have h1 : (f ((0:I), y) : A) = 1 := by rw [hf _ (Or.inl rfl)]; rfl
      have h2 : min x (0:I) = 0 := min_eq_right bot_le
      simp only [RR, h0, h1, h2, sub_self, norm_zero, implies_true, true_and]
      linarith
    | succ n ih =>
      intro hn x y
      obtain ⟨ih1, ih2⟩ := ih (by omega) x y
      have hq : ∀ m : ℕ, m ≤ M → ((qq M m : I) : ℝ) = m / M := fun m hm => by
        rw [qq, projIcc_of_mem]
        exact ⟨by positivity, (div_le_one hM0).2 (by exact_mod_cast hm)⟩
      have hlt : (n:ℝ) / M ≤ ((n+1 : ℕ) : ℝ) / M := by gcongr; simp
      have hex : ((n+1 : ℕ) : ℝ) / M ≤ x → (RR M μ (n+1) (x, y) : A) = f (qq M (n+1), y) := by
        intro hx
        rw [RR, ih1 (hlt.trans hx)]
        have : ψ M n (x : ℝ) = 1 := by
          rw [div_le_iff₀ hM0] at hx
          push_cast at hx
          rw [ψ, min_eq_left (by linarith), max_eq_right zero_le_one]
        simp only [this, one_smul]
        exact hμe n y
      refine ⟨hex, ?_⟩
      rcases le_total (((n+1 : ℕ) : ℝ) / M) x with hx | hx
      · have : min x (qq M (n+1)) = qq M (n+1) := min_eq_right (Subtype.coe_le_coe.1 (by rw [hq _ hn]; exact hx))
        rw [hex hx, this, sub_self, norm_zero]; linarith
      have hm1 : min x (qq M (n+1)) = x := min_eq_left (Subtype.coe_le_coe.1 (by rw [hq _ hn]; exact hx))
      rw [hm1]
      rcases le_total ((n : ℝ) / M) x with hx' | hx'
      · rw [RR, ih1 hx']
        have h1 : ‖exp ((ψ M n (x:ℝ) • μ n y : k) : A) - 1‖ < ρ₀ / 4 := by
          refine hexp _ (lt_of_le_of_lt ?_ (hμs n y))
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (ψ_abs _ _ _)
        have h2 : ‖(f (qq M n, y) : A) - f (x, y)‖ < ρ₀ / 4 := by
          refine (hstep _ _ _ ?_).trans_le ((min_le_right _ _).trans (min_le_right _ _))
          refine lt_of_le_of_lt ?_ hM
          rw [hq n (by omega), abs_sub_comm, abs_of_nonneg (by linarith)]
          have : ((n+1 : ℕ) : ℝ) / M = n / M + 1 / M := by push_cast; ring
          linarith
        have h3 : (f (qq M n, y) : A) * exp ((ψ M n (x:ℝ) • μ n y : k) : A) - f (x, y) =
            f (qq M n, y) * (exp ((ψ M n (x:ℝ) • μ n y : k) : A) - 1) + (f (qq M n, y) - f (x, y)) := by
          rw [mul_sub, mul_one]; abel
        rw [h3]
        calc _ ≤ ‖(f (qq M n, y) : A)‖ * ‖exp ((ψ M n (x:ℝ) • μ n y : k) : A) - 1‖ +
              ‖(f (qq M n, y) : A) - f (x, y)‖ :=
              (norm_add_le _ _).trans (add_le_add_left (norm_mul_le _ _) _)
          _ ≤ 1 * ‖exp ((ψ M n (x:ℝ) • μ n y : k) : A) - 1‖ + ‖(f (qq M n, y) : A) - f (x, y)‖ := by
              gcongr; exact norm_le_one h (f _).2
          _ < ρ₀ / 2 := by linarith
      · have hψ : ψ M n (x:ℝ) = 0 := by
          rw [le_div_iff₀ hM0] at hx'
          rw [ψ, max_eq_left]
          exact (min_le_right _ _).trans (by linarith)
        have hm2 : min x (qq M n) = x :=
          min_eq_left (Subtype.coe_le_coe.1 (by rw [hq n (by omega)]; exact hx'))
        rw [hm2] at ih2
        rw [RR, hψ, zero_smul]
        simpa using ih2
  have hqM : qq M M = 1 := by simp [qq, div_self hM0.ne']
  have hRf : ∀ z : I × I, ‖(RR M μ M z : A) - f z‖ < ρ₀ / 2 := by
    rintro ⟨x, y⟩
    have := (hinv M le_rfl x y).2
    rwa [hqM, min_eq_left (show x ≤ 1 from x.2.2)] at this
  have hR1 : ∀ y : I, (RR M μ M (1, y) : A) = 1 := by
    intro y
    rw [(hinv M le_rfl 1 y).1 (by rw [div_self hM0.ne']; simp), hqM, hf _ (Or.inr (Or.inl rfl))]; rfl
  -- replace the coefficients by polynomials
  let Φ : C((ℕ → C(I, k)) × (I × I), A) := ⟨fun p => RR M p.1 M p.2, RR_cont M M⟩
  have hB : Tendsto (fun m : ℕ => fun i => bernsteinApproximation m (μ i)) atTop (𝓝 μ) :=
    tendsto_pi_nhds.2 fun i => bernsteinApproximation_uniform (μ i)
  have hΦ : Tendsto (fun m : ℕ => Φ.curry fun i => bernsteinApproximation m (μ i)) atTop
      (𝓝 (Φ.curry μ)) := (Φ.curry.continuous.tendsto μ).comp hB
  let κ := min (min ρ δ₂) (min δ₃ (ρ₀ / 4))
  have hκ : 0 < κ := lt_min (lt_min hρ hδ₂) (lt_min hδ₃ (by linarith))
  obtain ⟨m, hm, hm0⟩ := ((Metric.tendsto_nhds.1 hΦ κ hκ).and (eventually_ne_atTop 0)).exists
  let μ' : ℕ → C(I, k) := fun i => bernsteinApproximation m (μ i)
  have hRR : ∀ z, ‖(RR M μ' M z : A) - RR M μ M z‖ < κ := fun z => by
    have := (ContinuousMap.dist_apply_le_dist (f := Φ.curry μ') (g := Φ.curry μ) z).trans_lt hm
    rwa [dist_eq_norm] at this
  let e : I → A := fun y => RR M μ' M (1, y)
  have he : ∀ y, ‖e y - 1‖ < κ := fun y => by have := hRR (1, y); rwa [hR1] at this
  have heK : ∀ y, e y ∈ K := fun y => RR_mem h M μ' M (1, y)
  have hel : LocallyLipschitz e :=
    (RR_lip M μ' (fun n => bern_lip m (μ n)) M).comp (LipschitzWith.prodMk_left (1:I)).locallyLipschitz
  have hLe : LocallyLipschitz fun y => L (e y) := by
    intro y
    obtain ⟨C', t, ht, hC'⟩ := hel y
    refine ⟨C * C', t, ht, hC.comp hC' fun y _ => hUb ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact (he y).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  let G : I × I → A := fun z => RR M μ' M z * exp (((-(z.1 : ℝ)) • L (e z.2) : k) : A)
  have hGl : LocallyLipschitz G := by
    refine locLip_mul (RR_lip M μ' (fun n => bern_lip m (μ n)) M) (locLip_exp (locLip_smul ?_
      (hLe.comp locLip_snd)))
    exact locLip_fst.neg
  have hGK : ∀ z, G z ∈ K := fun z => K.mul_mem (RR_mem h _ _ _ _) (h.ex _ (Subtype.mem _))
  have hG1 : ∀ z ∈ bd, G z = 1 := by
    rintro ⟨x, y⟩ hz
    rcases hz with hx | hx | hy
    · change x = 0 at hx
      subst hx
      have h1 := RR_one M μ' M ((0:I), y) (Or.inl rfl)
      simp only [G, h1, Icc.coe_zero, neg_zero, zero_smul, one_mul]; simp
    · change x = 1 at hx
      subst hx
      have h1 := (hr _ ((he y).trans_le ((min_le_left _ _).trans (min_le_left _ _)))).2 (heK y)
      change e y * exp (((-((1:I) : ℝ)) • L (e y) : k) : A) = 1
      rw [Icc.coe_one, neg_smul, one_smul, Submodule.coe_neg]
      nth_rw 1 [← h1]
      exact exp_mul_neg _
    · have h0 : ∀ n, μ' n y = 0 := by
        intro n
        rw [← hμ0 n y hy]
        rcases hy with hy | hy
        · change y = 0 at hy; rw [hy]; exact bernsteinApproximation.apply_zero _ _
        · change y = 1 at hy; rw [hy]; exact bernsteinApproximation.apply_one hm0 _
      have h1 : ∀ x : I, (RR M μ' M (x, y) : A) = 1 := fun x => RR_one M μ' M (x, y) (Or.inr h0)
      change RR M μ' M (x, y) * exp (((-(x : ℝ)) • L (RR M μ' M (1, y)) : k) : A) = 1
      rw [h1, h1, hL1, smul_zero]; simp
  let g : C(I × I, K) := ⟨fun z => ⟨G z, hGK z⟩, hGl.continuous.subtype_mk _⟩
  have hg1 : ∀ z ∈ bd, g z = 1 := fun z hz => Subtype.ext (hG1 z hz)
  refine ⟨g, hclose f g ⟨1, hf⟩ ⟨1, hg1⟩ fun z => ?_, hg1, hGl⟩
  change ‖G z - f z‖ < ρ₀
  have h1 : ‖exp (((-(z.1 : ℝ)) • L (e z.2) : k) : A) - 1‖ < ρ₀ / 4 := by
    refine hexp _ (lt_of_le_of_lt ?_ (hLs _ ((he z.2).trans_le ((min_le_left _ _).trans (min_le_right _ _)))))
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg z.1.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) z.1.2.2
  have h2 := hRR z
  have h2' : κ ≤ ρ₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : G z - f z = RR M μ' M z * (exp (((-(z.1 : ℝ)) • L (e z.2) : k) : A) - 1) +
      (RR M μ' M z - RR M μ M z) + (RR M μ M z - f z) := by
    simp only [G, mul_sub, mul_one]; abel
  rw [h3]
  calc _ ≤ ‖(RR M μ' M z : A)‖ * ‖exp (((-(z.1 : ℝ)) • L (e z.2) : k) : A) - 1‖ +
        ‖(RR M μ' M z : A) - RR M μ M z‖ + ‖(RR M μ M z : A) - f z‖ :=
        (norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
          (add_le_add_left (norm_mul_le _ _) _)) _)
    _ ≤ 1 * ‖exp (((-(z.1 : ℝ)) • L (e z.2) : k) : A) - 1‖ +
        ‖(RR M μ' M z : A) - RR M μ M z‖ + ‖(RR M μ M z : A) - f z‖ := by
        gcongr; exact norm_le_one h (RR_mem h _ _ _ _)
    _ < ρ₀ := by linarith [hRf z]
end Pi2
end
end

/-! ### Part: Roots -/
section
noncomputable section
namespace Pi2
open Module

/-- Simultaneous normal form of a commuting family of skew operators. -/
theorem roots {W T : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup T] [Module ℝ T] [FiniteDimensional ℝ T]
    (B : LinearMap.BilinForm ℝ W) (hBs : ∀ x y, B x y = B y x) (hBp : ∀ x, x ≠ 0 → 0 < B x x)
    (ad : T →ₗ[ℝ] (W →ₗ[ℝ] W)) (hsk : ∀ t x y, B (ad t x) y = - B x (ad t y))
    (hcomm : ∀ s t x, ad s (ad t x) = ad t (ad s x)) :
    ∃ (ι : Type) (_ : Finite ι) (U₀ : Submodule ℝ W) (U : ι → Submodule ℝ W) (l : ι → T →ₗ[ℝ] ℝ)
      (J : ι → W →ₗ[ℝ] W), U₀ ⊔ (⨆ i, U i) = ⊤ ∧ (∀ x ∈ U₀, ∀ t, ad t x = 0) ∧
      ∀ i, l i ≠ 0 ∧ U i ≠ ⊥ ∧ ∀ x ∈ U i, J i x ∈ U i ∧ J i (J i x) = -x ∧ ∀ t, ad t x = l i t • J i x := by
  classical
  let c : InnerProductSpace.Core ℝ W :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => by simpa using hBs y x
      re_inner_nonneg := fun x => by
        by_cases hx : x = 0
        · simp [hx]
        · simpa using (hBp x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by by_contra h; exact (hBp x h).ne' hx }
  let _ : NormedAddCommGroup W := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ W := InnerProductSpace.ofCore c.toCore
  have hin : ∀ x y : W, inner ℝ x y = B x y := fun x y => rfl
  let b := Module.finBasis ℝ T
  let n := finrank ℝ T
  let Q : Fin n × Fin n → (W →ₗ[ℝ] W) := fun p => (ad (b p.1)).comp (ad (b p.2))
  have hQs : ∀ p, (Q p).IsSymmetric := by
    intro p x y
    rw [hin, hin]
    change B (ad _ (ad _ x)) y = B x (ad _ (ad _ y))
    rw [hsk, hsk, neg_neg, hcomm]
  have hQc : ∀ p q, Commute (Q p) (Q q) := by
    intro p q
    ext x
    change ad _ (ad _ (ad _ (ad _ x))) = ad _ (ad _ (ad _ (ad _ x)))
    rw [hcomm (b p.2) (b q.1), hcomm (b p.1) (b q.1), hcomm (b p.2) (b q.2), hcomm (b p.1) (b q.2)]
  let E : (Fin n × Fin n → ℝ) → Submodule ℝ W := fun α => ⨅ j, End.eigenspace (Q j) (α j)
  have hint : DirectSum.IsInternal E :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hQs (fun p q _ => hQc p q)
  have hfin : {α | E α ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep hint.submodule_iSupIndep
  have htop : ⨆ α, E α = ⊤ := hint.submodule_iSup_eq_top
  -- the bilinear form on each joint eigenspace
  let q : (Fin n × Fin n → ℝ) → T → T → ℝ := fun α s t => ∑ i, ∑ j, b.repr s i * b.repr t j * α (i, j)
  have hq : ∀ α, ∀ x ∈ E α, ∀ s t, ad s (ad t x) = q α s t • x := by
    intro α x hx s t
    have h1 : ∀ i j, ad (b i) (ad (b j) x) = α (i, j) • x := fun i j =>
      End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hx (i, j))
    conv_lhs => rw [← b.sum_repr s, ← b.sum_repr t]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h1, q, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring
  have hinv : ∀ α, ∀ x ∈ E α, ∀ t, ad t x ∈ E α := by
    intro α x hx t
    refine (Submodule.mem_iInf _).2 fun p => End.mem_eigenspace_iff.2 ?_
    change ad _ (ad _ (ad t x)) = _
    rw [hcomm _ t, hcomm _ t, ← map_smul]
    congr 1
    exact End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hx p)
  let G : Set (Fin n × Fin n → ℝ) := {α | E α ≠ ⊥ ∧ ∃ x ∈ E α, ∃ t, ad t x ≠ 0}
  have hGf : G.Finite := hfin.subset fun α hα => hα.1
  have key : ∀ α : G, ∃ (l : T →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] W), l ≠ 0 ∧ ∀ x ∈ E α,
      J x ∈ E α ∧ J (J x) = -x ∧ ∀ t, ad t x = l t • J x := by
    rintro ⟨α, hα, x, hx, t, hne⟩
    have hx0 : x ≠ 0 := by rintro rfl; simp at hne
    have h1 : B (ad t x) (ad t x) = -(q α t t) * B x x := by
      rw [hsk, hq α x hx]; simp
    have h2 : 0 < -(q α t t) := by
      have h3 := hBp _ hne; rw [h1] at h3
      exact pos_of_mul_pos_left h3 (hBp x hx0).le
    set a := Real.sqrt (-(q α t t)) with ha
    have ha0 : 0 < a := Real.sqrt_pos.2 h2
    have haa : a * a = -(q α t t) := Real.mul_self_sqrt h2.le
    have hqt : ∀ y ∈ E α, ∀ s, ad s y = (q α t s / q α t t) • ad t y := by
      intro y hy s
      have h3 : ad t (ad t (ad s y)) = q α t t • ad s y := hq α _ (hinv α y hy s) t t
      rw [hq α y hy t s, map_smul] at h3
      have h4 : q α t t ≠ 0 := by linarith
      rw [div_eq_inv_mul, mul_smul, h3, smul_smul, inv_mul_cancel₀ h4, one_smul]
    let l : T →ₗ[ℝ] ℝ :=
      { toFun := fun s => -(q α t s) / a
        map_add' := fun s s' => by
          simp only [q, map_add, Finsupp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]; ring
        map_smul' := fun r s => by
          simp only [q, map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [mul_div_assoc', mul_neg, Finset.mul_sum]
          congr 2
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring }
    refine ⟨l, a⁻¹ • ad t, ?_, fun y hy => ⟨?_, ?_, fun s => ?_⟩⟩
    · intro h0
      have h3 : l t = 0 := by rw [h0]; rfl
      change -(q α t t) / a = 0 at h3
      exact (div_pos h2 ha0).ne' h3
    · exact (E α).smul_mem _ (hinv α y hy t)
    · simp only [LinearMap.smul_apply, map_smul, hq α y hy, smul_smul]
      have : a⁻¹ * (a⁻¹ * q α t t) = -1 := by
        have : q α t t = -(a * a) := by linarith
        rw [this]; field_simp
      rw [this, neg_one_smul]
    · rw [hqt y hy s]
      change _ = (-(q α t s) / a) • (a⁻¹ • ad t y)
      rw [smul_smul]; congr 1
      have h4 : q α t t = -(a * a) := by linarith
      rw [h4]; field_simp
  choose l J hl hJ using key
  have : Finite G := hGf
  let e := Finite.equivFin G
  refine ⟨Fin (Nat.card G), inferInstance, ⨆ α : {α // α ∉ G}, E α, fun i => E (e.symm i),
    fun i => l (e.symm i), fun i => J (e.symm i), ?_, ?_, fun i => ⟨hl _, (e.symm i).2.1, hJ _⟩⟩
  · rw [eq_top_iff, ← htop]
    refine iSup_le fun α => ?_
    by_cases hα : α ∈ G
    · refine le_trans ?_ le_sup_right
      refine le_trans ?_ (le_iSup _ (e ⟨α, hα⟩))
      show E α ≤ E (e.symm (e ⟨α, hα⟩)).1
      rw [e.symm_apply_apply]
    · exact le_trans (le_iSup (fun α : {α // α ∉ G} => E α) ⟨α, hα⟩) le_sup_left
  · intro x hx t
    have : (⨆ α : {α // α ∉ G}, E α) ≤ LinearMap.ker (ad t) := by
      refine iSup_le fun α y hy => ?_
      by_contra hne
      exact α.2 ⟨fun hb => hne (by rw [hb, Submodule.mem_bot] at hy; simp [hy]), y, hy, t, hne⟩
    exact this hx
end Pi2
end
end

/-! ### Part: Crit -/
section
open Set Filter Topology NormedSpace unitInterval Module

noncomputable section
namespace Pi2
section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Conjugation by `exp X` on a plane on which `X` acts as an infinitesimal rotation. -/
lemma exp_plane {X y z : A} {l : ℝ} (h1 : X * y - y * X = l • z) (h2 : X * z - z * X = -(l • y)) :
    exp X * y = (Real.cos l • y + Real.sin l • z) * exp X := by
  let w : ℝ → A := fun s => Real.cos (l * s) • y + Real.sin (l * s) • z
  have hw : ∀ s, HasDerivAt w (X * w s - w s * X) s := by
    intro s
    have hl : HasDerivAt (fun s : ℝ => l * s) l s := by simpa using (hasDerivAt_id s).const_mul l
    have hc := (hl.cos.smul_const y).add (hl.sin.smul_const z)
    have e1 : X * w s - w s * X = (-Real.sin (l * s) * l) • y + (Real.cos (l * s) * l) • z := by
      have : X * w s - w s * X = Real.cos (l * s) • (X * y - y * X) + Real.sin (l * s) • (X * z - z * X) := by
        simp only [w, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
      rw [this, h1, h2, smul_neg, smul_smul, smul_smul, ← neg_smul, add_comm]; congr 2; ring
    rw [e1]; exact hc
  have hu : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (s • (-X)) * w s * exp (s • X)) 0 s := by
    intro s
    have h3 := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) s).mul (hw s)).mul
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X s)
    have e2 : (exp (s • (-X)) * (-X) * w s + exp (s • (-X)) * (X * w s - w s * X)) * exp (s • X) +
        exp (s • (-X)) * w s * (X * exp (s • X)) = 0 := by noncomm_ring
    rw [← e2]; exact h3
  have hc := is_const_of_deriv_eq_zero (fun t => (hu t).differentiableAt) (fun t => (hu t).deriv) 1 0
  simp only [one_smul, zero_smul, exp_zero, one_mul, mul_one] at hc
  have hw0 : w 0 = y := by simp [w]
  have hw1 : w 1 = Real.cos l • y + Real.sin l • z := by simp [w]
  rw [hw0, hw1] at hc
  calc exp X * y = exp X * (exp (-X) * (Real.cos l • y + Real.sin l • z) * exp X) := by rw [hc]
    _ = _ := by rw [← mul_assoc, ← mul_assoc, exp_mul_neg, one_mul]
end

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A] [FiniteDimensional ℝ A] {k : Submodule ℝ A} {K : Submonoid A}

/-- The bracket of `k`. -/
def br (h : Cpt k K) : k →ₗ[ℝ] k →ₗ[ℝ] k :=
  LinearMap.mk₂ ℝ (fun X Y => ⟨(X : A) * Y - Y * X, h.br _ X.2 _ Y.2⟩)
    (fun _ _ _ => Subtype.ext (by simp only [Submodule.coe_add, add_mul, mul_add]; abel))
    (fun _ _ _ => Subtype.ext (by simp [smul_sub]))
    (fun _ _ _ => Subtype.ext (by simp only [Submodule.coe_add, add_mul, mul_add]; abel))
    (fun _ _ _ => Subtype.ext (by simp [smul_sub]))

@[simp] lemma br_coe (h : Cpt k K) (X Y : k) : (br h X Y : A) = X * Y - Y * X := rfl

/-- The adjoint action of `K` on `k`. -/
def Ad (h : Cpt k K) (a : K) : k →ₗ[ℝ] k where
  toFun X := ⟨a * X * star (a : A), h.ad _ a.2 _ X.2⟩
  map_add' _ _ := Subtype.ext (by simp [mul_add, add_mul])
  map_smul' _ _ := Subtype.ext (by simp)

@[simp] lemma Ad_coe (h : Cpt k K) (a : K) (X : k) : (Ad h a X : A) = a * X * star (a : A) := rfl

/-- An inner product on `k` invariant under `K`. -/
structure IP (h : Cpt k K) (B : LinearMap.BilinForm ℝ k) : Prop where
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x
  br : ∀ x y z, B (br h x y) z = - B y (br h x z)
  ad : ∀ a x y, B (Ad h a x) (Ad h a y) = B x y

lemma br_anti (h : Cpt k K) (X Y : k) : br h X Y = - br h Y X := Subtype.ext (by simp)

lemma br_jac (h : Cpt k K) {S T : k} (hST : br h S T = 0) (X : k) :
    br h S (br h T X) = br h T (br h S X) := by
  have h1 : (S : A) * T = T * S := sub_eq_zero.1 (congrArg Subtype.val hST)
  apply Subtype.ext
  simp only [br_coe]
  have : (S : A) * (T * X - X * T) - (T * X - X * T) * S - (T * (S * X - X * S) - (S * X - X * S) * T)
      = (S * T - T * S) * X - X * (S * T - T * S) := by noncomm_ring
  rw [← sub_eq_zero, this, h1]; simp

/-- A maximal abelian subspace. -/
lemma exists_max (h : Cpt k K) : ∃ t : Submodule ℝ k, (∀ X ∈ t, ∀ Y ∈ t, br h X Y = 0) ∧
    ∀ Z, (∀ X ∈ t, br h X Z = 0) → Z ∈ t := by
  let S : Set (Submodule ℝ k) := {t | ∀ X ∈ t, ∀ Y ∈ t, br h X Y = 0}
  have hS : S.Nonempty := ⟨⊥, fun X hX Y _ => by rw [(Submodule.mem_bot ℝ).1 hX]; simp⟩
  obtain ⟨t, ht, hmax⟩ := (wellFounded_gt (α := Submodule ℝ k)).has_min S hS
  refine ⟨t, ht, fun Z hZ => ?_⟩
  have h1 : t ⊔ Submodule.span ℝ {Z} ∈ S := by
    intro X hX Y hY
    obtain ⟨x, hx, x', hx', rfl⟩ := Submodule.mem_sup.1 hX
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 hY
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy'
    have h2 : br h Z Z = 0 := Subtype.ext (by simp)
    have h3 : br h Z y = 0 := by rw [br_anti, hZ y hy, neg_zero]
    simp [ht x hx y hy, hZ x hx, h2, h3]
  have h2 : t ⊔ Submodule.span ℝ {Z} = t := by
    by_contra hne
    exact hmax _ h1 (lt_of_le_of_ne le_sup_left (Ne.symm hne))
  rw [← h2]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self Z)

lemma K_compact (h : Cpt k K) : IsCompact (K : Set A) := by
  have : ProperSpace A := FiniteDimensional.proper ℝ A
  refine Metric.isCompact_of_isClosed_isBounded h.closed ?_
  exact (Metric.isBounded_closedBall (x := (0:A)) (r := 1)).subset fun a ha => by
    simpa using norm_le_one h ha

/-- Every element is conjugate to one commuting with a given `H`. -/
lemma conj_comm (h : Cpt k K) {B : LinearMap.BilinForm ℝ k} (hB : IP h B) (H X : k) :
    ∃ a : K, br h (Ad h a X) H = 0 := by
  have hc : CompactSpace K := isCompact_iff_compactSpace.1 (K_compact h)
  have hcont : ∀ Z : k, Continuous fun a : K => B (Ad h a Z) H := by
    intro Z
    have h1 : Continuous fun a : K => Ad h a Z :=
      Continuous.subtype_mk ((continuous_subtype_val.mul continuous_const).mul
        (continuous_star.comp continuous_subtype_val)) _
    exact (LinearMap.continuous_of_finiteDimensional (B.flip H)).comp h1
  obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := K)) (hcont X).continuousOn
  refine ⟨a, ?_⟩
  set Z := Ad h a X with hZ
  have key : ∀ Y : k, B (br h Y Z) H = 0 := by
    intro Y
    let F : ℝ → k := fun s => Ad h (ek h (s • Y)) Z
    have hF : HasDerivAt F (br h Y Z) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => exp (s • (Y : A))) (Y : A) 0 := by
        simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (Y : A) (0:ℝ)
      have h2 : HasDerivAt (fun s : ℝ => exp (s • (-Y : A))) (-Y : A) 0 := by
        simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Y : A) (0:ℝ)
      have h3 := (h1.mul_const (Z : A)).mul h2
      have h4 : HasDerivAt (fun s => (F s : A)) (br h Y Z : A) 0 := by
        have e : (fun s => (F s : A)) = fun s : ℝ => exp (s • (Y : A)) * Z * exp (s • (-Y : A)) := by
          funext s
          simp only [F, Ad_coe, ek, ContinuousMap.coe_mk, Submodule.coe_smul, star_exp, smul_neg]
          rw [h.skew _ (k.smul_mem s Y.2)]
        rw [e]
        have e3 : (br h Y Z : A) = (Y : A) * Z * exp ((0:ℝ) • (-Y : A)) +
            exp ((0:ℝ) • (Y : A)) * Z * (-Y : A) := by
          simp [sub_eq_add_neg]
        rw [e3]; exact h3
      obtain ⟨P, hP⟩ := leftInv (k := k) k.subtypeL Subtype.val_injective
      have h5 := P.hasFDerivAt.comp_hasDerivAt (0:ℝ) h4
      have e1 : (P ∘ fun s => (F s : A)) = F := by funext s; exact hP (F s)
      rw [e1] at h5
      have e2 : P (br h Y Z : A) = br h Y Z := hP (br h Y Z)
      rwa [e2] at h5
    have hφ : HasDerivAt (fun s => B (F s) H) (B (br h Y Z) H) 0 := by
      exact (LinearMap.toContinuousLinearMap (B.flip H)).hasFDerivAt.comp_hasDerivAt (0:ℝ) hF
    have hmax : IsLocalMax (fun s => B (F s) H) 0 := by
      refine Eventually.of_forall fun s => ?_
      have e1 : ∀ s, F s = Ad h (ek h (s • Y) * a) X := fun s => by
        apply Subtype.ext
        simp only [F, hZ, Ad_coe, Submonoid.coe_mul, star_mul, mul_assoc]
      have e2 : F 0 = Ad h a X := by rw [e1]; apply Subtype.ext; simp [ek]
      simp only [e2]
      rw [e1]
      exact ha (mem_univ _)
    exact hmax.hasDerivAt_eq_zero hφ
  have h1 := key (br h Z H)
  by_contra hne
  have h2 : br h (br h Z H) Z = - br h Z (br h Z H) := br_anti h _ _
  rw [h2, map_neg, LinearMap.neg_apply, hB.br, neg_neg] at h1
  exact (hB.pos _ hne).ne' h1
end Pi2
end
end

/-! ### Part: Crit2 -/
section
open Set Filter Topology NormedSpace unitInterval Module

noncomputable section
namespace Pi2
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A] [FiniteDimensional ℝ A] {k : Submodule ℝ A} {K : Submonoid A}

/-- A root plane of the maximal abelian subspace `t`. -/
structure Rt (h : Cpt k K) (t : Submodule ℝ k) (l : t →ₗ[ℝ] ℝ) (U : Submodule ℝ k) (J : k →ₗ[ℝ] k) :
    Prop where
  ne : l ≠ 0
  bot : U ≠ ⊥
  mem : ∀ x ∈ U, J x ∈ U
  sq : ∀ x ∈ U, J (J x) = -x
  act : ∀ x ∈ U, ∀ s : t, br h s x = l s • J x

lemma Rt.ad {h : Cpt k K} {t : Submodule ℝ k} {l : t →ₗ[ℝ] ℝ} {U : Submodule ℝ k} {J : k →ₗ[ℝ] k}
    (R : Rt h t l U J) (s : t) {x : k} (hx : x ∈ U) :
    Ad h (ek h s) x = Real.cos (l s) • x + Real.sin (l s) • J x := by
  have h1 : ((s : k) : A) * x - x * (s : k) = l s • (J x : A) := by
    have := congrArg Subtype.val (R.act x hx s); simpa using this
  have h2 : ((s : k) : A) * (J x : k) - (J x : k) * (s : k) = -(l s • (x : A)) := by
    have := congrArg Subtype.val (R.act (J x) (R.mem x hx) s)
    rw [R.sq x hx] at this; simpa using this
  apply Subtype.ext
  have h3 := exp_plane h1 h2
  have h4 := h.uni' _ (h.ex _ (s : k).2)
  change exp ((s : k) : A) * x * star (exp ((s : k) : A)) = _
  rw [h3, mul_assoc, h4, mul_one]; rfl

/-- If `exp X` commutes with more than `X` does, then `X` lies on a wall. -/
lemma wall (h : Cpt k K) {B : LinearMap.BilinForm ℝ k} (hB : IP h B) {t : Submodule ℝ k} {ι : Type}
    {U₀ : Submodule ℝ k} {U : ι → Submodule ℝ k} {l : ι → t →ₗ[ℝ] ℝ} {J : ι → k →ₗ[ℝ] k}
    (htop : U₀ ⊔ (⨆ i, U i) = ⊤) (h0 : ∀ x ∈ U₀, ∀ s : t, br h s x = 0)
    (hR : ∀ i, Rt h t (l i) (U i) (J i)) (s : t) (Y : k) (h1 : Ad h (ek h s) Y = Y)
    (h2 : br h s Y ≠ 0) : ∃ i, Real.cos (l i s) = 1 := by
  by_contra! hc
  let D : k →ₗ[ℝ] k := Ad h (ek h s) - LinearMap.id
  have hU : (⨆ i, U i) ≤ LinearMap.range D := by
    refine iSup_le fun i x hx => ?_
    set c := Real.cos (l i s)
    set e := Real.sin (l i s)
    have hd : (c - 1) ^ 2 + e ^ 2 ≠ 0 := by
      have : 0 < (c - 1) ^ 2 := by have := sub_ne_zero.2 (hc i); positivity
      positivity
    refine ⟨((c - 1) ^ 2 + e ^ 2)⁻¹ • ((c - 1) • x - e • J i x), ?_⟩
    have e1 : D x = (c - 1) • x + e • J i x := by
      simp only [D, LinearMap.sub_apply, LinearMap.id_apply, (hR i).ad s hx]; module
    have e2 : D (J i x) = (c - 1) • J i x - e • x := by
      simp only [D, LinearMap.sub_apply, LinearMap.id_apply, (hR i).ad s ((hR i).mem x hx),
        (hR i).sq x hx]; module
    rw [map_smul, map_sub, map_smul, map_smul, e1, e2]
    have e3 : (c - 1) • ((c - 1) • x + e • J i x) - e • ((c - 1) • J i x - e • x) =
        ((c - 1) ^ 2 + e ^ 2) • x := by module
    rw [e3, smul_smul, inv_mul_cancel₀ hd, one_smul]
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : Y ∈ U₀ ⊔ ⨆ i, U i)
  have hp1 : Ad h (ek h s) p = p := by
    have h3 : ((s : k) : A) * p = p * (s : k) := sub_eq_zero.1 (congrArg Subtype.val (h0 p hp s))
    have h4 : Commute (exp ((s : k) : A)) (p : A) := (Commute.exp_left h3)
    apply Subtype.ext
    change exp ((s : k) : A) * p * star (exp ((s : k) : A)) = _
    rw [h4.eq, mul_assoc, h.uni' _ (h.ex _ (s : k).2), mul_one]
  have hq1 : Ad h (ek h s) q = q := by
    rw [← hpq, map_add, hp1] at h1; exact add_left_cancel h1
  obtain ⟨r, hr⟩ := hU hq
  have hq0 : q = 0 := by
    by_contra hne
    refine (hB.pos q hne).ne' ?_
    have e1 : B q q = B q (Ad h (ek h s) r) - B q r := by
      rw [← map_sub]; congr 1; exact hr.symm
    have e2 : B q (Ad h (ek h s) r) = B q r := by
      conv_lhs => rw [← hq1]
      exact hB.ad _ _ _
    rw [e1, e2, sub_self]
  apply h2
  rw [← hpq, hq0, add_zero, h0 p hp s]

/-- A regular element of `t`. -/
lemma regular (h : Cpt k K) {B : LinearMap.BilinForm ℝ k} (hB : IP h B) {t : Submodule ℝ k} {ι : Type}
    [Finite ι] (hmax : ∀ Z, (∀ X ∈ t, br h X Z = 0) → Z ∈ t)
    {U₀ : Submodule ℝ k} {U : ι → Submodule ℝ k} {l : ι → t →ₗ[ℝ] ℝ} {J : ι → k →ₗ[ℝ] k}
    (htop : U₀ ⊔ (⨆ i, U i) = ⊤) (h0 : ∀ x ∈ U₀, ∀ s : t, br h s x = 0)
    (hR : ∀ i, Rt h t (l i) (U i) (J i)) : ∃ H : k, ∀ Z, br h Z H = 0 → Z ∈ t := by
  obtain ⟨H, hH⟩ : ∃ H : t, ∀ i, l i H ≠ 0 := by
    have := Module.Dual.exists_forall_ne_zero_of_forall_exists (K := ℝ) l fun i => by
      by_contra! hc; exact (hR i).ne (LinearMap.ext hc)
    exact this
  refine ⟨H, fun Z hZ => ?_⟩
  have hU : (⨆ i, U i) ≤ LinearMap.range (br h H) := by
    refine iSup_le fun i x hx => ⟨-(l i H)⁻¹ • J i x, ?_⟩
    rw [map_smul, (hR i).act _ ((hR i).mem x hx), (hR i).sq x hx, smul_smul]
    rw [neg_mul, inv_mul_cancel₀ (hH i)]; simp
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : Z ∈ U₀ ⊔ ⨆ i, U i)
  have hq1 : br h H q = 0 := by
    rw [br_anti, neg_eq_zero, ← hpq, map_add, h0 p hp, zero_add] at hZ; exact hZ
  obtain ⟨r, hr⟩ := hU hq
  have hq0 : q = 0 := by
    by_contra hne
    refine (hB.pos q hne).ne' ?_
    have e1 : B q q = B (br h H r) q := by rw [hr]
    rw [e1, hB.br, hq1]; simp
  refine hmax Z fun X hX => ?_
  rw [← hpq, hq0, add_zero, h0 p hp ⟨X, hX⟩]

/-- Product coordinates near a point of `K`. -/
lemma coord (h : Cpt k K) (Q m : Submodule ℝ k) (hQ : Q ⊔ m = ⊤) (b₀ : K) :
    ∀ᶠ b : K in 𝓝 b₀, ∃ w ∈ Q, ∃ z ∈ m, (b : A) = b₀ * (exp (w : A) * exp (z : A)) := by
  obtain ⟨L, hL, hL1, hLc, hLe, hLK⟩ := logk h
  let F₀ : Q × m → A := fun p => exp ((p.1 : k) : A) * exp ((p.2 : k) : A)
  have hE : ∀ S : Submodule ℝ k, HasStrictFDerivAt (fun p : S => exp ((p : k) : A))
      (k.subtypeL.comp S.subtypeL) 0 := by
    intro S
    have h1 : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A) ((k.subtypeL.comp S.subtypeL) (0 : S)) := by
      simpa using hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
    exact h1.comp (0 : S) (k.subtypeL.comp S.subtypeL).hasStrictFDerivAt
  have hF0 : F₀ 0 = 1 := by simp [F₀]
  have hF₀ : HasStrictFDerivAt F₀ (k.subtypeL.comp (Q.subtypeL.coprod m.subtypeL)) 0 := by
    have a1 : HasStrictFDerivAt (fun p : Q × m => exp ((p.1 : k) : A))
        ((k.subtypeL.comp Q.subtypeL).comp (ContinuousLinearMap.fst ℝ Q m)) 0 :=
      HasStrictFDerivAt.comp (0 : Q × m) (f := Prod.fst) (hE Q)
        (ContinuousLinearMap.fst ℝ Q m).hasStrictFDerivAt
    have a2 : HasStrictFDerivAt (fun p : Q × m => exp ((p.2 : k) : A))
        ((k.subtypeL.comp m.subtypeL).comp (ContinuousLinearMap.snd ℝ Q m)) 0 :=
      HasStrictFDerivAt.comp (0 : Q × m) (f := Prod.snd) (hE m)
        (ContinuousLinearMap.snd ℝ Q m).hasStrictFDerivAt
    have h1 := HasStrictFDerivAt.fun_mul' (x := (0 : Q × m)) a1 a2
    refine h1.congr_fderiv ?_
    ext p <;> simp
  have hdL : (fderiv ℝ L 1).comp k.subtypeL = ContinuousLinearMap.id ℝ k := by
    have h1 : HasStrictFDerivAt (fun X : k => exp (X : A)) k.subtypeL 0 := by
      have h2 : HasStrictFDerivAt (exp : A → A) (1 : A →L[ℝ] A) (k.subtypeL (0 : k)) := by
        simpa using hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)
      exact h2.comp (0 : k) k.subtypeL.hasStrictFDerivAt
    have h3 : HasFDerivAt L (fderiv ℝ L 1) (exp ((0 : k) : A)) := by simpa using hL.hasFDerivAt
    have h4 := h3.comp (0 : k) h1.hasFDerivAt
    have h5 : HasFDerivAt (fun X : k => X) ((fderiv ℝ L 1).comp k.subtypeL) 0 :=
      h4.congr_of_eventuallyEq (hLe.mono fun X hX => hX.symm)
    exact h5.unique (hasFDerivAt_id _)
  let F : Q × m → k := fun p => L (F₀ p)
  have hF : HasStrictFDerivAt F (Q.subtypeL.coprod m.subtypeL) 0 := by
    have h1 : HasStrictFDerivAt L (fderiv ℝ L 1) (F₀ 0) := by rw [hF0]; exact hL
    have h2 := h1.comp (0 : Q × m) hF₀
    rw [← ContinuousLinearMap.comp_assoc, hdL, ContinuousLinearMap.id_comp] at h2
    exact h2
  have hs : (Q.subtypeL.coprod m.subtypeL : Q × m →L[ℝ] k).range = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hQ ▸ Submodule.mem_top : x ∈ Q ⊔ m)
    exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), by simpa using e⟩
  have hmap : map F (𝓝 0) = 𝓝 (F 0) := HasStrictFDerivAt.map_nhds_eq_of_surj (f := F) hF hs
  have hF00 : F 0 = 0 := by simp only [F, hF0, hL1]
  have hcF : ContinuousAt F₀ 0 := hF₀.continuousAt
  have hS : {p : Q × m | F₀ p ∈ K → exp (L (F₀ p) : A) = F₀ p} ∈ 𝓝 (0 : Q × m) := by
    have : Tendsto F₀ (𝓝 0) (𝓝 1) := by rw [← hF0]; exact hcF
    exact this hLK
  have hI : F '' {p : Q × m | F₀ p ∈ K → exp (L (F₀ p) : A) = F₀ p} ∈ 𝓝 (0 : k) := by
    rw [← hF00, ← hmap]; exact image_mem_map hS
  let d : K → A := fun b => star (b₀ : A) * b
  have hd : Tendsto d (𝓝 b₀) (𝓝 1) := by
    have h1 : Continuous d := continuous_const.mul continuous_subtype_val
    have h2 : d b₀ = 1 := h.uni _ b₀.2
    rw [← h2]; exact h1.continuousAt
  have hLt : Tendsto (fun b => L (d b)) (𝓝 b₀) (𝓝 0) := by
    have h1 : Tendsto L (𝓝 1) (𝓝 0) := by
      have := hL.continuousAt.tendsto; rwa [hL1] at this
    exact h1.comp hd
  filter_upwards [hLt hI, hd hLK] with b ⟨⟨w, z⟩, hp, he⟩ hb2
  refine ⟨w, w.2, z, z.2, ?_⟩
  have h1 := hp (K.mul_mem (h.ex _ (w : k).2) (h.ex _ (z : k).2))
  have h2 := hb2 (K.mul_mem (h.inv _ b₀.2) b.2)
  have h3 : F₀ (w, z) = star (b₀ : A) * b := by
    have h4 : L (F₀ (w, z)) = L (d b) := he
    rw [h4, h2] at h1; exact h1.symm
  change (b : A) = b₀ * F₀ (w, z)
  rw [h3, ← mul_assoc, h.uni' _ b₀.2, one_mul]
end Pi2
end
end

/-! ### Part: Crit3 -/
section
open Set Filter Topology NormedSpace unitInterval Module

noncomputable section
namespace Pi2
universe u
variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A] [FiniteDimensional ℝ A] {k : Submodule ℝ A} {K : Submonoid A}

lemma finrank_pr {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (p q : Submodule ℝ V) : finrank ℝ (p.prod q) = finrank ℝ p + finrank ℝ q := by
  let e : (p.prod q) ≃ₗ[ℝ] p × q :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      invFun := fun y => ⟨(y.1, y.2), y.1.2, y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, finrank_prod]

lemma Rt.dim {h : Cpt k K} {t : Submodule ℝ k} (hab : ∀ X ∈ t, ∀ Y ∈ t, br h X Y = 0)
    {l : t →ₗ[ℝ] ℝ} {U : Submodule ℝ k} {J : k →ₗ[ℝ] k}
    (R : Rt h t l U J) : finrank ℝ t + 2 ≤ finrank ℝ (t ⊔ U : Submodule ℝ k) := by
  have hd : t ⊓ U = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hxU⟩
    obtain ⟨s, hs⟩ : ∃ s, l s ≠ 0 := by
      by_contra! hc; exact R.ne (LinearMap.ext hc)
    have h1 := R.act x hxU s
    rw [hab _ s.2 x hx] at h1
    have h2 : J x = 0 := (smul_eq_zero.1 h1.symm).resolve_left hs
    have h3 := R.sq x hxU
    rw [h2, map_zero] at h3
    exact (Submodule.mem_bot ℝ).2 (neg_eq_zero.1 h3.symm)
  have h2 : 2 ≤ finrank ℝ U := by
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 R.bot
    have hli : LinearIndependent ℝ ![(⟨y, hy⟩ : U), ⟨J y, R.mem y hy⟩] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have e1 : a • y + b • J y = 0 := congrArg Subtype.val hab
      have e2 : a • J y - b • y = 0 := by
        have := congrArg J e1
        rw [map_add, map_smul, map_smul, R.sq y hy, map_zero, smul_neg] at this
        rw [sub_eq_add_neg]; exact this
      have e3 : (a ^ 2 + b ^ 2) • y = 0 := by
        have : (a ^ 2 + b ^ 2) • y = a • (a • y + b • J y) - b • (a • J y - b • y) := by module
        rw [this, e1, e2]; simp
      have e4 := (smul_eq_zero.1 e3).resolve_right hy0
      constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
    simpa using hli.fintype_card_le_finrank
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq t U
  rw [hd, finrank_bot] at h3
  omega

/-- The critical values of `exp` are covered by countably many images of smaller dimension. -/
theorem crit (h : Cpt k K) {B : LinearMap.BilinForm ℝ k} (hB : IP h B) :
    ∃ (κ : Type u) (_ : Countable κ) (E : κ → Submodule ℝ (k × k)) (Φ : κ → k × k → A),
      (∀ j, finrank ℝ (E j) + 3 ≤ finrank ℝ k) ∧ (∀ j, ContDiff ℝ 1 (Φ j)) ∧
      ∀ X : k, X ∉ Om k → ∃ j, ∃ e ∈ E j, Φ j e = exp (X : A) := by
  obtain ⟨t, hab, hmax⟩ := exists_max h
  obtain ⟨ι, hι, U₀, U, l, J, htop, h0, hr⟩ := roots B hB.symm hB.pos ((br h).comp t.subtype)
    (fun s x y => hB.br _ _ _) (fun s s' x => br_jac h (hab _ s.2 _ s'.2) x)
  have hR : ∀ i, Rt h t (l i) (U i) (J i) := fun i =>
    { ne := (hr i).1, bot := (hr i).2.1, mem := fun x hx => ((hr i).2.2 x hx).1
      sq := fun x hx => ((hr i).2.2 x hx).2.1, act := fun x hx s => ((hr i).2.2 x hx).2.2 s }
  obtain ⟨H, hH⟩ := regular h hB hmax htop h0 hR
  have hc : CompactSpace K := isCompact_iff_compactSpace.1 (K_compact h)
  choose Q hQ using fun i => Submodule.exists_isCompl (t ⊔ U i)
  have hcov : ∀ i, ∃ S : Finset K, ∀ b : K, ∃ b₀ ∈ S, ∃ w ∈ Q i, ∃ z ∈ t ⊔ U i,
      (b : A) = b₀ * (exp (w : A) * exp (z : A)) := by
    intro i
    obtain ⟨S, -, hS⟩ := isCompact_univ.elim_nhds_subcover _ fun b₀ (_ : b₀ ∈ (univ : Set K)) =>
      coord h (Q i) (t ⊔ U i) (by rw [sup_comm]; exact (hQ i).sup_eq_top) b₀
    refine ⟨S, fun b => ?_⟩
    obtain ⟨b₀, hb, h1⟩ := mem_iUnion₂.1 (hS (mem_univ b))
    exact ⟨b₀, hb, h1⟩
  choose S hS using hcov
  have hT : ∀ (i : ι) (n : ℤ), ∃ T : t, l i T = n * (2 * Real.pi) := fun i n =>
    (LinearMap.surjective_iff_ne_zero.2 (hR i).ne) _
  choose T hT using hT
  refine ⟨Σ i : ι, (S i) × ℤ, inferInstance,
    fun j => (Q j.1).prod ((LinearMap.ker (l j.1)).map t.subtype),
    fun j p => (j.2.1 : K) * (exp (p.1 : A) * exp ((T j.1 j.2.2 : k) + p.2 : A) * exp (-p.1 : A)) *
      star ((j.2.1 : K) : A), fun j => ?_, fun j => ?_, fun X hX => ?_⟩
  · have h1 := (hR j.1).dim hab
    have h2 := Submodule.finrank_add_eq_of_isCompl (hQ j.1)
    have h3 := LinearMap.finrank_range_add_finrank_ker (l j.1)
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective_iff_ne_zero.2 (hR j.1).ne)] at h3
    have h4 : finrank ℝ ((LinearMap.ker (l j.1)).map t.subtype) = finrank ℝ (LinearMap.ker (l j.1)) :=
      (Submodule.equivMapOfInjective t.subtype t.subtype_injective _).finrank_eq.symm
    have h5 : finrank ℝ ((Q j.1).prod ((LinearMap.ker (l j.1)).map t.subtype)) =
        finrank ℝ (Q j.1) + finrank ℝ ((LinearMap.ker (l j.1)).map t.subtype) := by
      exact finrank_pr _ _
    simp only [finrank_top, finrank_self] at h3
    have h6 : finrank ℝ ((Q j.1).prod ((LinearMap.ker (l j.1)).map t.subtype)) + 3 ≤ finrank ℝ k := by
      omega
    exact h6
  · have e1 : ContDiff ℝ 1 (exp : A → A) := exp_contDiff
    have e2 : ContDiff ℝ 1 fun p : k × k => (p.1 : A) := k.subtypeL.contDiff.comp contDiff_fst
    have e3 : ContDiff ℝ 1 fun p : k × k => (p.2 : A) := k.subtypeL.contDiff.comp contDiff_snd
    exact (contDiff_const.mul (((e1.comp e2).mul (e1.comp (contDiff_const.add e3))).mul
      (e1.comp e2.neg))).mul contDiff_const
  · obtain ⟨Y, hY1, hY2⟩ : ∃ Y : k, exp (X : A) * Y = Y * exp (X : A) ∧ br h X Y ≠ 0 := by
      by_contra! hc
      apply hX
      change Function.Injective _
      rw [injective_iff_map_eq_zero]
      intro y hy
      exact Subtype.ext (dexp_inj (fun e => sub_eq_zero.1 (congrArg Subtype.val (hc y e))) hy)
    obtain ⟨a, ha⟩ := conj_comm h hB H X
    have hat := hH _ ha
    have hst : star (a : A) * a = 1 := h.uni _ a.2
    have hex : exp ((Ad h a X : k) : A) = a * exp (X : A) * star (a : A) := by
      let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
      have := exp_units_conj (⟨a, star a, h.uni' _ a.2, hst⟩ : Aˣ) (X : A)
      exact this
    have g1 : Ad h (ek h (Ad h a X)) (Ad h a Y) = Ad h a Y := by
      apply Subtype.ext
      change exp ((Ad h a X : k) : A) * (a * Y * star (a : A)) * star (exp ((Ad h a X : k) : A)) = (a : A) * Y * star (a : A)
      have e0 : exp ((Ad h a X : k) : A) * (a * Y * star (a : A)) = ((a : A) * Y * star (a : A)) * exp ((Ad h a X : k) : A) := by
        rw [hex]
        calc _ = a * exp (X : A) * (star (a : A) * a) * Y * star (a : A) := by noncomm_ring
          _ = a * (exp (X : A) * Y) * star (a : A) := by rw [hst]; noncomm_ring
          _ = a * Y * (star (a : A) * a) * exp (X : A) * star (a : A) := by rw [hY1, hst]; noncomm_ring
          _ = _ := by noncomm_ring
      rw [e0, mul_assoc, h.uni' _ (h.ex _ (Ad h a X).2), mul_one]
    have g2 : br h (Ad h a X) (Ad h a Y) ≠ 0 := by
      intro hc
      apply hY2
      have e0 : ((a : A) * X * star (a : A)) * ((a : A) * Y * star (a : A)) - ((a : A) * Y * star (a : A)) * ((a : A) * X * star (a : A)) = 0 :=
        congrArg Subtype.val hc
      apply Subtype.ext
      change (X : A) * Y - Y * X = 0
      have e1 : (X : A) * Y - Y * X = star (a : A) * (((a : A) * X * star (a : A)) * ((a : A) * Y * star (a : A)) -
          ((a : A) * Y * star (a : A)) * ((a : A) * X * star (a : A))) * a := by
        calc (X : A) * Y - Y * X = 1 * X * 1 * Y * 1 - 1 * Y * 1 * X * 1 := by simp
          _ = _ := by rw [← hst]; noncomm_ring
      rw [e1, e0]; simp
    obtain ⟨i, hi⟩ := wall h hB htop h0 hR ⟨Ad h a X, hat⟩ (Ad h a Y) g1 g2
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hi
    obtain ⟨b₀, hb₀, w, hw, z, hz, hb⟩ := hS i ⟨star (a : A), h.inv _ a.2⟩
    let T' : t := ⟨Ad h a X, hat⟩ - T i n
    have hT' : l i T' = 0 := by simp only [T', map_sub, hT, ← hn, sub_self]
    have hcz : Commute (exp (z : A)) (exp ((Ad h a X : k) : A)) := by
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.1 hz
      have c1 : Commute (z₁ : A) (exp ((Ad h a X : k) : A)) :=
        (Commute.exp_right (sub_eq_zero.1 (congrArg Subtype.val (hab _ hz₁ _ hat))))
      have c2 : Commute (z₂ : A) (exp ((Ad h a X : k) : A)) := by
        have e0 := (hR i).ad ⟨Ad h a X, hat⟩ hz₂
        have hsin : Real.sin (l i ⟨Ad h a X, hat⟩) = 0 := by
          have := Real.sin_sq_add_cos_sq (l i ⟨Ad h a X, hat⟩); rw [hi] at this
          nlinarith [this, sq_nonneg (Real.sin (l i ⟨Ad h a X, hat⟩))]
        rw [hi, hsin, one_smul, zero_smul, add_zero] at e0
        have e1 : exp ((Ad h a X : k) : A) * z₂ * star (exp ((Ad h a X : k) : A)) = z₂ :=
          congrArg Subtype.val e0
        have e2 := congrArg (· * exp ((Ad h a X : k) : A)) e1
        simp only [mul_assoc, h.uni _ (h.ex _ (Ad h a X).2), mul_one] at e2
        exact e2.symm
      exact Commute.exp_left (by simpa using c1.add_left c2)
    refine ⟨⟨i, ⟨b₀, hb₀⟩, n⟩, (w, T'), ⟨hw, ⟨T', hT', rfl⟩⟩, ?_⟩
    have e0 : ((T i n : k) : A) + ((T' : k) : A) = (Ad h a X : k) := by simp [T']
    have e1 : exp (X : A) = star (a : A) * exp ((Ad h a X : k) : A) * a := by
      rw [hex]
      calc exp (X : A) = 1 * exp (X : A) * 1 := by simp
        _ = _ := by rw [← hst]; noncomm_ring
    have e2 : (a : A) = exp (-(z : A)) * exp (-(w : A)) * star (b₀ : A) := by
      have := congrArg star hb
      simp only [star_star, star_mul, star_exp, h.skew _ w.2, h.skew _ z.2] at this
      exact this
    change (b₀ : A) * (exp (w : A) * exp (((T i n : k) : A) + ((T' : k) : A)) * exp (-(w : A))) * star (b₀ : A) = _
    have hb' : star (a : A) = b₀ * (exp (w : A) * exp (z : A)) := hb
    rw [e0, e1, hb']
    conv_rhs => rw [e2]
    have e3 : exp (z : A) * exp ((Ad h a X : k) : A) * exp (-(z : A)) = exp ((Ad h a X : k) : A) := by
      rw [hcz.eq, mul_assoc, exp_mul_neg, mul_one]
    calc _ = (b₀ : A) * exp (w : A) * (exp (z : A) * exp ((Ad h a X : k) : A) * exp (-(z : A))) *
          exp (-(w : A)) * star (b₀ : A) := by rw [e3]; noncomm_ring
      _ = _ := by noncomm_ring
end Pi2
end
end

/-! ### Part: Compact -/
section
open Set Filter Topology NormedSpace unitInterval Module
open scoped NNReal ENNReal

noncomputable section
namespace Pi2
universe u
variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [StarRing A]
  [CStarRing A] [FiniteDimensional ℝ A] {k : Submodule ℝ A} {K : Submonoid A}

lemma dim_sq (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    dimH (univ : Set (E × (I × I))) ≤ (finrank ℝ E + 2 : ℕ) := by
  let φ : E × (I × I) → E × (ℝ × ℝ) := Prod.map id (Prod.map Subtype.val Subtype.val)
  have hφ : Isometry φ := isometry_id.prodMap (isometry_subtype_coe.prodMap isometry_subtype_coe)
  rw [← hφ.dimH_image]
  refine (dimH_mono (subset_univ _)).trans ?_
  rw [Real.dimH_univ_eq_finrank]
  simp

/-- Some translate of a locally Lipschitz square avoids the critical values. -/
lemma avoid (h : Cpt k K) {B : LinearMap.BilinForm ℝ k} (hB : IP h B) (g : C(I × I, K))
    (hg : LocallyLipschitz fun z => (g z : A)) :
    ∃ v : k, ∀ z, ∀ X : k, exp (X : A) = exp (v : A) * g z → X ∈ Om k := by
  obtain ⟨κ, hκ, E, Φ, hE, hΦ, hc⟩ := crit h hB
  have : ProperSpace A := FiniteDimensional.proper ℝ A
  let P : (j : κ) → E j × (I × I) → A := fun j p => Φ j p.1 * star (g p.2 : A)
  have hP : ∀ j, LocallyLipschitz (P j) := by
    intro j
    have h1 : LocallyLipschitz fun p : E j × (I × I) => Φ j p.1 :=
      ((hΦ j).locallyLipschitz).comp
        ((LipschitzWith.subtype_val _).locallyLipschitz.comp LipschitzWith.prod_fst.locallyLipschitz)
    have h2 : LocallyLipschitz fun p : E j × (I × I) => star (g p.2 : A) :=
      (star_isometry (E := A)).lipschitz.locallyLipschitz.comp
        (hg.comp LipschitzWith.prod_snd.locallyLipschitz)
    exact locLip_mul h1 h2
  have hS : ∀ j, dimH (range (P j)) + 1 ≤ (finrank ℝ k : ℝ≥0∞) := by
    intro j
    have : ProperSpace (E j) := FiniteDimensional.proper ℝ (E j)
    have h1 : dimH (range (P j)) ≤ dimH (univ : Set (E j × (I × I))) :=
      dimH_range_le_of_locally_lipschitzOn (hP j)
    calc dimH (range (P j)) + 1 ≤ ((finrank ℝ (E j) + 2 : ℕ) : ℝ≥0∞) + 1 := by
          gcongr; exact h1.trans (dim_sq (E j))
      _ = ((finrank ℝ (E j) + 3 : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ _ := by exact_mod_cast hE j
  obtain ⟨v, hv⟩ : ∃ v : k, ∀ j, exp (v : A) ∉ range (P j) := by
    rcases isEmpty_or_nonempty κ with he | ⟨⟨j₀⟩⟩
    · exact ⟨0, fun j => (he.false j).elim⟩
    obtain ⟨L, hL, hL1, -, hLe, -⟩ := logk h
    obtain ⟨C, U, hU, hC⟩ := hL.exists_lipschitzOnWith
    have hN : ∀ᶠ v : k in 𝓝 (0 : k), L (exp (v : A)) = v ∧ exp (v : A) ∈ U := by
      have h1 : Tendsto (fun v : k => exp (v : A)) (𝓝 0) (𝓝 1) := by
        have h2 : Continuous fun v : k => exp (v : A) := exp_cont.comp continuous_subtype_val
        simpa using h2.tendsto 0
      exact hLe.and (h1 hU)
    have hd : dimH (L '' ((⋃ j, range (P j)) ∩ U)) < finrank ℝ k := by
      have h1 : dimH (L '' ((⋃ j, range (P j)) ∩ U)) ≤ dimH (⋃ j, range (P j)) :=
        ((hC.mono inter_subset_right).dimH_image_le).trans (dimH_mono inter_subset_left)
      have h2 : dimH (⋃ j, range (P j)) + 1 ≤ (finrank ℝ k : ℝ≥0∞) := by
        have : Nonempty κ := ⟨j₀⟩
        rw [dimH_iUnion, ENNReal.iSup_add]; exact iSup_le hS
      have h3 : dimH (⋃ j, range (P j)) ≠ ∞ := by
        intro h4; rw [h4] at h2; simp at h2
      exact h1.trans_lt ((ENNReal.lt_add_right h3 one_ne_zero).trans_le h2)
    have hdense := dense_compl_of_dimH_lt_finrank hd
    obtain ⟨v, hv1, hv2⟩ := hdense.inter_nhds_nonempty hN
    refine ⟨v, fun j hj => hv1 ⟨exp (v : A), ⟨mem_iUnion.2 ⟨j, hj⟩, hv2.2⟩, hv2.1⟩⟩
  refine ⟨v, fun z X hX => ?_⟩
  by_contra hXO
  obtain ⟨j, e, he, h1⟩ := hc X hXO
  refine hv j ⟨(⟨e, he⟩, z), ?_⟩
  change Φ j e * star (g z : A) = _
  rw [h1, hX, mul_assoc, h.uni' _ (g z).2, mul_one]

/-- **Compact case**: squares in `K` with boundary at `1` are null-homotopic. -/
theorem cpt_null (h : Cpt k K) {B : LinearMap.BilinForm ℝ k} (hB : IP h B) (hG : Gap k K)
    (f : C(I × I, K)) (hf : ∀ z ∈ bd, f z = 1) : Ho f (.const _ 1) := by
  obtain ⟨g, hfg, hg1, hgL⟩ := approx h f hf
  obtain ⟨v, hv⟩ := avoid h hB g hgL
  let g' : C(I × I, K) := ⟨fun z => ek h v * g z, continuous_const.mul g.continuous⟩
  obtain ⟨X, hX, hXb⟩ := sq_lift h hG g' v (fun z hz => by
    change ek h v * g z = ek h v; rw [hg1 z hz, mul_one])
    (fun z X hX => hv z X (congrArg Subtype.val hX))
  have h1 : (ek h).comp X = g' := ContinuousMap.ext hX
  have h2 : Ho g g' := by
    refine Ho.mk (fun p => ek h ((p.1 : ℝ) • v) * g p.2) ?_ (fun z => ?_) (fun z => ?_)
      fun t => ⟨ek h ((t : ℝ) • v), fun z hz => by simp only [hg1 z hz, mul_one]⟩
    · exact ((ek h).continuous.comp ((continuous_subtype_val.comp continuous_fst).smul
        continuous_const)).mul (g.continuous.comp continuous_snd)
    · apply Subtype.ext; simp [ek]
    · simp [g']
  refine (hfg.trans h2).trans ?_
  rw [← h1]
  exact contract h X ⟨v, hXb⟩
end Pi2
end
end

/-! ### Part: Sym -/
section
open Set Filter Topology NormedSpace unitInterval Module

noncomputable section
namespace Pi2

section fix
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- A vector fixed by `exp T` with `T` small is killed by `T`. -/
lemma fix_small : ∃ δ > 0, ∀ T : W →L[ℝ] W, ‖T‖ < δ → ∀ v, exp T v = v → T v = 0 := by
  have hc : ContinuousAt (exp : (W →L[ℝ] W) → (W →L[ℝ] W)) 0 := exp_cont.continuousAt
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 hc (1/2) (by norm_num)
  refine ⟨δ, hδ, fun T hT v hv => ?_⟩
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt (fun t : ℝ => exp (t • T) v - t • T v)
      (exp (t • T) (T v) - T v) (Icc 0 1) t := by
    intro t _
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) T t).clm_apply (hasDerivAt_const t v)
    have h2 := h1.sub ((hasDerivAt_id t).smul_const (T v))
    refine (HasDerivAt.congr_deriv h2 ?_).hasDerivWithinAt
    simp
  have hbd : ∀ t ∈ Ico (0:ℝ) 1, ‖exp (t • T) (T v) - T v‖ ≤ 1/2 * ‖T v‖ := by
    intro t ht
    have h1 : ‖t • T‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [norm_nonneg T, ht.2, ht.1]
    have h2 : ‖exp (t • T) - 1‖ < 1/2 := by
      have := hb (x := t • T) (by simpa using h1); simpa [dist_eq_norm] using this
    calc ‖exp (t • T) (T v) - T v‖ = ‖(exp (t • T) - 1) (T v)‖ := by simp
      _ ≤ ‖exp (t • T) - 1‖ * ‖T v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by gcongr
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd 1 (by simp)
  simp only [one_smul, zero_smul, exp_zero, ContinuousLinearMap.one_apply, hv, sub_zero, mul_one] at h
  have h2 : v - T v - v = -(T v) := by abel
  rw [h2, norm_neg] at h
  exact norm_eq_zero.1 (by linarith [norm_nonneg (T v)])

/-- `exp` of an operator on an eigenvector. -/
lemma exp_eig {T : W →L[ℝ] W} {v : W} {c : ℝ} (h : T v = c • v) : exp T v = Real.exp c • v := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-(t * c)) • exp (t • T) v) 0 t := by
    intro t
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) T t).clm_apply (hasDerivAt_const t v)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t * c))) (Real.exp (-(t * c)) * -c) t := by
      have := ((hasDerivAt_id t).mul_const c).neg.exp; simpa using this
    refine HasDerivAt.congr_deriv (h2.smul h1) ?_
    simp [h, smul_smul, mul_comm]
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  simp only [one_smul, zero_smul, exp_zero, one_mul, zero_mul, neg_zero, Real.exp_zero,
    ContinuousLinearMap.one_apply] at hc
  have h3 : Real.exp c • (Real.exp (-c) • exp T v) = Real.exp c • v := by rw [hc]
  rw [smul_smul, ← Real.exp_add] at h3; simpa using h3
end fix

section sym
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [CompleteSpace W]

/-- A vector fixed by `exp T` with `T` symmetric is killed by `T`. -/
lemma fix_sym {T : W →L[ℝ] W} (hT : (T : W →ₗ[ℝ] W).IsSymmetric) {v : W} (hv : exp T v = v) :
    T v = 0 := by
  let b := hT.eigenvectorBasis rfl
  let c := hT.eigenvalues rfl
  have hb : ∀ i, T (b i) = c i • b i := fun i => by
    exact_mod_cast hT.apply_eigenvectorBasis rfl i
  have hv' : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
  have h1 : exp T v = ∑ i, (b.repr v i * Real.exp (c i)) • b i := by
    conv_lhs => rw [hv']
    simp only [map_sum, map_smul, exp_eig (hb _), smul_smul]
  have h2 : T v = ∑ i, (b.repr v i * c i) • b i := by
    conv_lhs => rw [hv']
    simp only [map_sum, map_smul, hb, smul_smul]
  have h3 : ∀ i, b.repr v i * Real.exp (c i) = b.repr v i := by
    intro i
    have h4 : ∑ i, (b.repr v i * Real.exp (c i) - b.repr v i) • b i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← h1, ← hv', hv, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 b.orthonormal.linearIndependent _ h4 i)
  rw [h2]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h5 : b.repr v i * (Real.exp (c i) - 1) = 0 := by rw [mul_sub, h3, mul_one, sub_self]
  rcases mul_eq_zero.1 h5 with h6 | h6
  · rw [h6]; simp
  · have h7 : c i = 0 := (Real.exp_eq_one_iff _).1 (by linarith)
    rw [h7]; simp

/-- A positive definite operator has a symmetric logarithm. -/
lemma exists_log (P : End W) (hP : star P = P) (hp : ∀ v, v ≠ 0 → 0 < inner ℝ (P v) v) :
    ∃ S : End W, star S = S ∧ exp S = P := by
  have hs : (P : W →ₗ[ℝ] W).IsSymmetric := by
    intro x y
    have := ContinuousLinearMap.adjoint_inner_left P y x
    rw [← ContinuousLinearMap.star_eq_adjoint, hP] at this
    exact this
  let b := hs.eigenvectorBasis rfl
  let c := hs.eigenvalues rfl
  have hb : ∀ i, P (b i) = c i • b i := fun i => by
    exact_mod_cast hs.apply_eigenvectorBasis rfl i
  have hc : ∀ i, 0 < c i := by
    intro i
    have := hp (b i) (b.orthonormal.ne_zero i)
    rw [hb, inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i] at this
    simpa using this
  let S₀ : W →ₗ[ℝ] W := b.toBasis.constr ℝ fun i => Real.log (c i) • b i
  let S : End W := LinearMap.toContinuousLinearMap S₀
  have hS : ∀ i, S (b i) = Real.log (c i) • b i := fun i => by
    change S₀ (b i) = _
    have := b.toBasis.constr_basis ℝ (fun i => Real.log (c i) • b i) i
    rw [OrthonormalBasis.coe_toBasis] at this; exact this
  refine ⟨S, ?_, ?_⟩
  · rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => ?_)
    refine InnerProductSpace.ext_inner_right_basis b.toBasis fun j => ?_
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
    rw [ContinuousLinearMap.adjoint_inner_left, hS, hS, inner_smul_left, inner_smul_right]
    by_cases hij : i = j
    · subst hij; simp
    · rw [b.orthonormal.2 hij]; simp
  · refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => ?_)
    simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
    rw [exp_eig (hS i), Real.exp_log (hc i), hb]
end sym
end Pi2
end
end

/-! ### Part: Brk -/
section
open Set Filter Topology NormedSpace unitInterval Module

noncomputable section
namespace Pi2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

/-- Bilinear products on `E`. -/
def Bil (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E →L[ℝ] E

instance : NormedAddCommGroup (Bil E) := inferInstanceAs (NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E))
instance : NormedSpace ℝ (Bil E) := inferInstanceAs (NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E))
instance : FiniteDimensional ℝ (Bil E) := inferInstanceAs (FiniteDimensional ℝ (E →L[ℝ] E →L[ℝ] E))
instance : CompleteSpace (Bil E) := inferInstanceAs (CompleteSpace (E →L[ℝ] E →L[ℝ] E))

/-- Evaluation of a product. -/
def ap : Bil E →L[ℝ] (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] E)

/-- The product with a given table. -/
def mkB : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] Bil E := ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] E)

@[simp] lemma ap_mkB (f : E →L[ℝ] E →L[ℝ] E) : ap (mkB f) = f := rfl

lemma Bil.ext {β γ : Bil E} (h : ∀ x y, ap β x y = ap γ x y) : β = γ :=
  ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => h x y

/-- Infinitesimal action of operators on products. -/
def rho (X : End E) : Bil E →L[ℝ] Bil E := LinearMap.toContinuousLinearMap
  { toFun := fun β => mkB ((ContinuousLinearMap.compL ℝ E E E X).comp (ap β) - (ap β).comp X -
      ((ContinuousLinearMap.compL ℝ E E E).flip X).comp (ap β))
    map_add' := fun β γ => Bil.ext fun x y => by simp; abel
    map_smul' := fun c β => Bil.ext fun x y => by simp [smul_sub] }

@[simp] lemma rho_apply (X : End E) (β : Bil E) (x y : E) :
    ap (rho X β) x y = X (ap β x y) - ap β (X x) y - ap β x (X y) := by simp [rho]

lemma rho_cont : Continuous (rho : End E → Bil E →L[ℝ] Bil E) := by
  let r : End E →ₗ[ℝ] (Bil E →L[ℝ] Bil E) :=
    { toFun := rho
      map_add' := fun X Y => ContinuousLinearMap.ext fun β => Bil.ext fun x y => by simp; abel
      map_smul' := fun c X => ContinuousLinearMap.ext fun β => Bil.ext fun x y => by simp [smul_sub] }
  exact LinearMap.continuous_of_finiteDimensional r

lemma bilD {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {γ : ℝ → F →L[ℝ] G →L[ℝ] H} {γ' : F →L[ℝ] G →L[ℝ] H} {u : ℝ → F} {u' : F}
  {v : ℝ → G} {v' : G} {t : ℝ}
  (h : HasDerivAt γ γ' t) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
  HasDerivAt (fun t => γ t (u t) (v t)) (γ' (u t) (v t) + γ t u' (v t) + γ t (u t) v') t := by
  have h1 : HasDerivAt (fun t => γ t (u t)) (γ' (u t) + γ t u') t := h.clm_apply hu
  exact h1.clm_apply hv

lemma apD {γ : ℝ → Bil E} {γ' : Bil E} {u v : ℝ → E} {u' v' : E} {t : ℝ} (h : HasDerivAt γ γ' t)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun t => ap (γ t) (u t) (v t))
      (ap γ' (u t) (v t) + ap (γ t) u' (v t) + ap (γ t) (u t) v') t := by
  have h3 : HasDerivAt (fun t => ap (γ t)) (ap γ') t := h
  exact bilD (F := E) (G := E) (H := E) h3 hu hv

lemma exp_rho (X : End E) (β : Bil E) (x y : E) :
    ap (exp (rho X) β) (exp X x) (exp X y) = exp X (ap β x y) := by
  let γ : ℝ → Bil E := fun t => exp (t • rho X) β
  have hγ : ∀ t, HasDerivAt γ (rho X (γ t)) t := fun t => by
    have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (rho X) t).clm_apply (hasDerivAt_const t β)
    simpa using this
  have he : ∀ (v : E) (t : ℝ), HasDerivAt (fun t : ℝ => exp (t • X) v) (X (exp (t • X) v)) t := by
    intro v t
    have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t).clm_apply (hasDerivAt_const t v)
    simpa using this
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • (-X)) (ap (γ t) (exp (t • X) x) (exp (t • X) y))) 0 t := by
    intro t
    have h1 := apD (hγ t) (he x t) (he y t)
    have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) t).clm_apply h1
    refine h2.congr_deriv ?_
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply, map_neg,
      ContinuousLinearMap.add_apply, rho_apply, map_add, map_sub]
    abel
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) 1 0
  simp only [one_smul, zero_smul, exp_zero, ContinuousLinearMap.one_apply, γ] at hc
  have hs : ∀ v, exp X (exp (-X) v) = v := fun v => by
    rw [← ContinuousLinearMap.mul_apply, exp_mul_neg]; rfl
  rw [← hc, hs]

/-- Automorphisms of a product. -/
def Aut (β : Bil E) : Submonoid (End E) where
  carrier := {g | IsUnit g ∧ ∀ x y, g (ap β x y) = ap β (g x) (g y)}
  one_mem' := ⟨isUnit_one, fun _ _ => rfl⟩
  mul_mem' := fun {a b} ha hb => ⟨ha.1.mul hb.1, fun x y => by
    simp only [ContinuousLinearMap.mul_apply, hb.2, ha.2]⟩

lemma exp_unit (X : End E) : IsUnit (exp X) :=
  ⟨⟨exp X, exp (-X), exp_mul_neg X, exp_neg_mul X⟩, rfl⟩

lemma exp_mem_Aut {β : Bil E} {X : End E} : exp X ∈ Aut β ↔ exp (rho X) β = β := by
  constructor
  · intro h
    have hs : ∀ v, exp X (exp (-X) v) = v := fun v => by
      rw [← ContinuousLinearMap.mul_apply, exp_mul_neg]; rfl
    refine Bil.ext fun x y => ?_
    have := exp_rho X β (exp (-X) x) (exp (-X) y)
    rw [h.2, hs, hs] at this; rw [this]
  · intro h
    refine ⟨exp_unit X, fun x y => ?_⟩
    have := exp_rho X β x y
    rw [h] at this; exact this.symm

lemma exp_of_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {T : W →L[ℝ] W} {v : W} (h : T v = 0) : exp T v = v := by
  have := exp_eig (T := T) (v := v) (c := 0) (by simpa using h); simpa using this

lemma der_exp {β : Bil E} {X : End E} (h : rho X β = 0) : exp X ∈ Aut β :=
  exp_mem_Aut.2 (exp_of_zero h)

lemma der_small (β : Bil E) : ∃ δ > 0, ∀ X : End E, ‖X‖ < δ → exp X ∈ Aut β → rho X β = 0 := by
  obtain ⟨δ, hδ, h⟩ := fix_small (W := Bil E)
  have h0 : rho (0 : End E) = 0 := ContinuousLinearMap.ext fun β => Bil.ext fun x y => by simp
  have hc : ContinuousAt (rho : End E → _) 0 := rho_cont.continuousAt
  obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.1 hc δ hδ
  refine ⟨ε, hε, fun X hX he => h _ ?_ _ (exp_mem_Aut.1 he)⟩
  have := hb (x := X) (by simpa using hX)
  simpa [h0] using this

lemma sym_of_star {S : End E} (h : star S = S) : (S : E →ₗ[ℝ] E).IsSymmetric := by
  intro x y
  have := ContinuousLinearMap.adjoint_inner_left S y x
  rw [← ContinuousLinearMap.star_eq_adjoint, h] at this
  exact this

lemma eig_sym {S : End E} (hS : star S = S) {c : ℝ} {w : E} (h : exp S w = Real.exp c • w) :
    S w = c • w := by
  have h1 : exp (S - c • (1 : End E)) w = w := by
    have h2 : Commute S (-(c • (1 : End E))) := ((Commute.one_right S).smul_right c).neg_right
    rw [sub_eq_add_neg, exp_add_comm' h2, h2.exp.eq, ContinuousLinearMap.mul_apply, h, map_smul]
    have h3 : exp (-(c • (1 : End E))) w = Real.exp (-c) • w := exp_eig (by simp)
    rw [h3, smul_smul, ← Real.exp_add]; simp
  have h4 : star (S - c • (1 : End E)) = S - c • (1 : End E) := by simp [hS]
  have h5 := fix_sym (sym_of_star h4) h1
  have h6 : S w - c • w = 0 := by simpa using h5
  exact sub_eq_zero.1 h6

/-- An eigenbasis for a symmetric operator. -/
lemma eig_basis {S : End E} (hS : star S = S) : ∃ (b : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (c : Fin (finrank ℝ E) → ℝ), ∀ i, S (b i) = c i • b i :=
  ⟨(sym_of_star hS).eigenvectorBasis rfl, (sym_of_star hS).eigenvalues rfl, fun i => by
    exact_mod_cast (sym_of_star hS).apply_eigenvectorBasis rfl i⟩

lemma exp_inj_sym {S T : End E} (hS : star S = S) (hT : star T = T) (h : exp S = exp T) : S = T := by
  obtain ⟨b, c, hb⟩ := eig_basis hT
  refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => ?_)
  simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
  rw [hb, eig_sym hS (by rw [h, exp_eig (hb i)])]

/-- The symmetric logarithm of an automorphism is a derivation. -/
lemma der_sym {β : Bil E} {S : End E} (hS : star S = S) (h : exp S ∈ Aut β) : rho S β = 0 := by
  obtain ⟨b, c, hb⟩ := eig_basis hS
  have h0 : ap (rho S β) = 0 := by
   refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => ?_)
   refine ContinuousLinearMap.coe_injective (b.toBasis.ext fun j => ?_)
   simp only [OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
   have h1 : S (ap β (b i) (b j)) = (c i + c j) • ap β (b i) (b j) := by
     refine eig_sym hS ?_
     rw [h.2, exp_eig (hb i), exp_eig (hb j), map_smul, map_smul, ContinuousLinearMap.smul_apply,
       smul_smul, Real.exp_add, mul_comm]
   rw [rho_apply, h1, hb, hb, map_smul, map_smul, ContinuousLinearMap.smul_apply, add_smul]
   simp
  exact h0

lemma norm_sym {S : End E} (hS : star S = S) {R : ℝ} (hR : 1 ≤ R) (h1 : ‖exp S‖ ≤ R)
    (h2 : ‖exp (-S)‖ ≤ R) : ‖S‖ ≤ Real.log R := by
  obtain ⟨b, c, hb⟩ := eig_basis hS
  have hR0 : 0 < R := by linarith
  have hc : ∀ i, |c i| ≤ Real.log R := by
    intro i
    have e1 : ‖exp S (b i)‖ ≤ R := ((exp S).le_opNorm _).trans (by rw [b.orthonormal.1 i, mul_one]; exact h1)
    have e2 : ‖exp (-S) (b i)‖ ≤ R := ((exp (-S)).le_opNorm _).trans (by rw [b.orthonormal.1 i, mul_one]; exact h2)
    rw [exp_eig (hb i), norm_smul, b.orthonormal.1 i, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le] at e1
    rw [exp_eig (c := -c i) (by simp [hb]), norm_smul, b.orthonormal.1 i, mul_one,
      Real.norm_of_nonneg (Real.exp_pos _).le] at e2
    rw [abs_le']
    exact ⟨(Real.le_log_iff_exp_le hR0).2 e1, (Real.le_log_iff_exp_le hR0).2 e2⟩
  have hl := Real.log_nonneg hR
  refine S.opNorm_le_bound hl fun v => ?_
  have e3 : ∀ i, inner ℝ (b i) (S v) = c i * inner ℝ (b i) v := by
    intro i
    have := sym_of_star hS (b i) v
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, hb, inner_smul_left]; simp
  have e4 : ‖S v‖ ^ 2 ≤ (Real.log R * ‖v‖) ^ 2 := by
    rw [← b.sum_sq_norm_inner_right, mul_pow, ← b.sum_sq_norm_inner_right v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [e3, norm_mul, mul_pow]
    gcongr
    simpa using hc i
  exact le_of_sq_le_sq e4 (by positivity)
end Pi2
end
end

/-! ### Part: Polar -/
section
open Set Filter Topology NormedSpace unitInterval Module

noncomputable section
namespace Pi2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

/-- Skew derivations. -/
def kk (β : Bil E) : Submodule ℝ (End E) where
  carrier := {X | star X = -X ∧ rho X β = 0}
  zero_mem' := ⟨by simp, Bil.ext fun x y => by simp⟩
  add_mem' := fun {X Y} hX hY => ⟨by rw [star_add, hX.1, hY.1]; abel, Bil.ext fun x y => by
    have h1 := congrArg (fun γ => ap γ x y) hX.2
    have h2 := congrArg (fun γ => ap γ x y) hY.2
    simp only [rho_apply, map_zero, ContinuousLinearMap.zero_apply] at h1 h2
    have h3 : ap (rho (X + Y) β) x y = (X (ap β x y) - ap β (X x) y - ap β x (X y)) +
      (Y (ap β x y) - ap β (Y x) y - ap β x (Y y)) := by simp; abel
    rw [h3, h1, h2]; simp⟩
  smul_mem' := fun c X hX => ⟨by simp [hX.1], Bil.ext fun x y => by
    have h1 := congrArg (fun γ => ap γ x y) hX.2
    simp only [rho_apply, map_zero, ContinuousLinearMap.zero_apply] at h1
    have h3 : ap (rho (c • X) β) x y = c • (X (ap β x y) - ap β (X x) y - ap β x (X y)) := by
      simp [smul_sub]
    rw [h3, h1]; simp⟩

/-- Orthogonal automorphisms. -/
def KK (β : Bil E) : Submonoid (End E) where
  carrier := {a | star a * a = 1 ∧ a * star a = 1 ∧ a ∈ Aut β}
  one_mem' := ⟨by simp, by simp, one_mem _⟩
  mul_mem' := fun {a b} ha hb => ⟨by
    rw [star_mul, mul_assoc, ← mul_assoc (star a), ha.1, one_mul, hb.1], by
    rw [star_mul, mul_assoc, ← mul_assoc b, hb.2.1, one_mul, ha.2.1], mul_mem ha.2.2 hb.2.2⟩

lemma der_iff {β : Bil E} {X : End E} :
    rho X β = 0 ↔ ∀ x y, X (ap β x y) = ap β (X x) y + ap β x (X y) := by
  constructor
  · intro h x y
    have h1 := congrArg (fun γ => ap γ x y) h
    simp only [rho_apply, map_zero, ContinuousLinearMap.zero_apply] at h1
    rw [sub_sub] at h1; exact sub_eq_zero.1 h1
  · intro h; refine Bil.ext fun x y => ?_
    rw [rho_apply, h]; simp

lemma Aut_inv {β : Bil E} {a b : End E} (ha : a ∈ Aut β) (h1 : a * b = 1) (h2 : b * a = 1) :
    b ∈ Aut β := by
  refine ⟨⟨⟨b, a, h2, h1⟩, rfl⟩, fun x y => ?_⟩
  have h3 : ∀ v, a (b v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, h1]; rfl
  have h4 : ∀ v, b (a v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, h2]; rfl
  have h5 := ha.2 (b x) (b y)
  rw [h3, h3] at h5
  rw [← h5, h4]

lemma ap_cont (β : Bil E) : Continuous fun p : E × E => ap β p.1 p.2 := by
  exact ((ap β).continuous.comp continuous_fst).clm_apply continuous_snd

lemma kk_cpt (β : Bil E) : Cpt (kk β) (KK β) where
  skew := fun X hX => hX.1
  br := fun X hX Y hY => by
    refine ⟨by rw [star_sub, star_mul, star_mul, hX.1, hY.1]; noncomm_ring, ?_⟩
    have h1 := der_iff.1 hX.2
    have h2 := der_iff.1 hY.2
    refine der_iff.2 fun x y => ?_
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, h1, h2, map_add, map_sub]
    abel
  inv := fun a ha => ⟨by rw [star_star]; exact ha.2.1, by rw [star_star]; exact ha.1,
    Aut_inv ha.2.2 ha.2.1 ha.1⟩
  uni := fun a ha => ha.1
  uni' := fun a ha => ha.2.1
  closed := by
    have : (KK β : Set (End E)) = {a | star a * a = 1} ∩ ({a | a * star a = 1} ∩
        ⋂ x, ⋂ y, {a | a (ap β x y) = ap β (a x) (a y)}) := by
      ext a
      constructor
      · intro h; exact ⟨h.1, h.2.1, mem_iInter₂.2 h.2.2.2⟩
      · intro h; exact ⟨h.1, h.2.1, ⟨⟨a, star a, h.2.1, h.1⟩, rfl⟩, mem_iInter₂.1 h.2.2⟩
    rw [this]
    have hv : ∀ v : E, Continuous fun a : End E => a v := fun v =>
      (ContinuousLinearMap.apply ℝ E v).continuous
    refine (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      ((isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
        (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (hv _) ?_))
    exact (ap_cont β).comp ((hv x).prodMk (hv y))
  ex := fun X hX => by
    have h1 : star (exp X) = exp (-X) := by rw [star_exp, hX.1]
    exact ⟨by rw [h1, exp_neg_mul], by rw [h1, exp_mul_neg], der_exp hX.2⟩
  ad := fun a ha X hX => by
    refine ⟨by rw [star_mul, star_mul, star_star, hX.1]; noncomm_ring, ?_⟩
    have h1 := der_iff.1 hX.2
    have h2 := Aut_inv ha.2.2 ha.2.1 ha.1
    have h3 : ∀ v, a (star a v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, ha.2.1]; rfl
    refine der_iff.2 fun x y => ?_
    simp only [ContinuousLinearMap.mul_apply, h2.2, h1, map_add, ha.2.2.2, h3]
  nb := fun δ hδ => by
    obtain ⟨δ₁, hδ₁, hd⟩ := der_small β
    have h0 : HasStrictFDerivAt (exp : End E → End E) ((ContinuousLinearEquiv.refl ℝ (End E) :
        End E ≃L[ℝ] End E) : End E →L[ℝ] End E) 0 := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := End E)
    let T := h0.toOpenPartialHomeomorph (exp : End E → End E)
    have hT0 : (0 : End E) ∈ T.source := h0.mem_toOpenPartialHomeomorph_source
    obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 T.open_source 0 hT0
    let r' := min r (min δ δ₁)
    have hr' : 0 < r' := lt_min hr (lt_min hδ hδ₁)
    have hm := h0.map_nhds_eq_of_equiv
    have hI : (exp : End E → End E) '' Metric.ball 0 r' ∈ 𝓝 (1 : End E) := by
      have := image_mem_map (m := (exp : End E → End E)) (Metric.ball_mem_nhds (0 : End E) hr')
      rw [hm] at this; simpa using this
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hI
    refine ⟨ε, hε, fun a ha h => ?_⟩
    obtain ⟨X, hX, he⟩ := hb (show a ∈ Metric.ball 1 ε by simpa [dist_eq_norm] using h)
    have hX' : ‖X‖ < r' := by simpa using hX
    have h1 : ‖X‖ < r := hX'.trans_le (min_le_left _ _)
    have h2 : ‖X‖ < δ := hX'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : ‖X‖ < δ₁ := hX'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨X, ⟨?_, hd X h3 (by rw [he]; exact ha.2.2)⟩, h2, he⟩
    have h4 : exp (star X) = exp (-X) := by
      have h5 : star a = exp (-X) := by
        calc star a = star a * (exp X * exp (-X)) := by rw [exp_mul_neg, mul_one]
          _ = _ := by rw [he, ← mul_assoc, ha.1, one_mul]
      rw [← h5, ← he, star_exp]
    have h6 : ‖star X‖ < r := by
      have : ‖star X‖ = ‖X‖ := LinearIsometryEquiv.norm_map (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)) X
      rw [this]; exact h1
    exact T.injOn (hrT (by rw [mem_ball_zero_iff]; exact h6)) (hrT (by simpa using h1)) h4

/-- The trace form. -/
def trB (k : Submodule ℝ (End E)) : LinearMap.BilinForm ℝ k :=
  LinearMap.mk₂ ℝ (fun X Y => -LinearMap.trace ℝ E (((X : End E) * (Y : End E) : End E) : E →ₗ[ℝ] E))
    (fun X Y Z => by simp [add_mul]; ring) (fun c X Y => by simp)
    (fun X Y Z => by simp [mul_add]; ring) (fun c X Y => by simp)

lemma trB_apply (k : Submodule ℝ (End E)) (X Y : k) :
    trB k X Y = -LinearMap.trace ℝ E (((X : End E) * (Y : End E) : End E) : E →ₗ[ℝ] E) := rfl

lemma tr_comm (a b : End E) : LinearMap.trace ℝ E ((a * b : End E) : E →ₗ[ℝ] E) =
    LinearMap.trace ℝ E ((b * a : End E) : E →ₗ[ℝ] E) :=
  LinearMap.trace_mul_comm ℝ (a : E →ₗ[ℝ] E) b

lemma tr_star_pos {X : End E} (h : X ≠ 0) :
    0 < LinearMap.trace ℝ E ((star X * X : End E) : E →ₗ[ℝ] E) := by
  let b := stdOrthonormalBasis ℝ E
  have e : LinearMap.trace ℝ E ((star X * X : End E) : E →ₗ[ℝ] E) = ∑ i, ‖X (b i)‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    change inner ℝ (b i) (star X (X (b i))) = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  rw [e]
  obtain ⟨i, hi⟩ : ∃ i, X (b i) ≠ 0 := by
    by_contra! hc
    exact h (ContinuousLinearMap.coe_injective (b.toBasis.ext fun i => by simpa using hc i))
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩

lemma kk_IP (β : Bil E) : IP (kk_cpt β) (trB (kk β)) where
  symm := fun X Y => by rw [trB_apply, trB_apply, tr_comm]
  pos := fun X hX => by
    have h1 : (X : End E) ≠ 0 := fun h => hX (Subtype.ext h)
    have h2 := tr_star_pos h1
    rw [X.2.1] at h2
    rw [trB_apply]; simpa using h2
  br := fun X Y Z => by
    rw [trB_apply, trB_apply, br_coe, br_coe, neg_neg]
    have e1 : ((X : End E) * Y - Y * X) * Z = X * (Y * Z) - Y * X * Z := by noncomm_ring
    have e2 : (Y : End E) * (X * Z - Z * X) = Y * X * Z - (Y * Z) * X := by noncomm_ring
    have h1 := tr_comm (X : End E) (Y * Z)
    rw [e1, e2, ContinuousLinearMap.coe_sub, ContinuousLinearMap.coe_sub, map_sub, map_sub, h1]; ring
  ad := fun a X Y => by
    rw [trB_apply, trB_apply, Ad_coe, Ad_coe]
    have e1 : (a : End E) * X * star (a : End E) * (a * Y * star (a : End E)) =
        a * (X * Y * star (a : End E)) := by
      calc _ = (a : End E) * X * (star (a : End E) * a) * Y * star (a : End E) := by noncomm_ring
        _ = _ := by rw [a.2.1]; noncomm_ring
    have e2 : (X : End E) * Y * star (a : End E) * a = X * Y := by rw [mul_assoc, a.2.1, mul_one]
    rw [e1, tr_comm, e2]

lemma kk_gap (β : Bil E) : Gap (kk β) (KK β) := fun a₀ _ => by
  obtain ⟨θ, h1, h2, h3⟩ := gap_end a₀
  exact ⟨θ, h1, h2, h3.mono fun a ha X hX => ha X hX.1⟩

/-- Squares of automorphisms contract when the automorphism group is closed under transposes. -/
theorem aut_null (β : Bil E) (hst : ∀ g ∈ Aut β, star g ∈ Aut β) (f : C(I × I, Aut β))
    (hf : ∀ z ∈ bd, f z = 1) : Ho f (.const _ 1) := by
  have hu : ∀ z, IsUnit (f z : End E) := fun z => (f z).2.1
  have hinv : ∀ z, (f z : End E) * Ring.inverse (f z : End E) = 1 := fun z => Ring.mul_inverse_cancel _ (hu z)
  have hinv' : ∀ z, Ring.inverse (f z : End E) * (f z : End E) = 1 := fun z => Ring.inverse_mul_cancel _ (hu z)
  have hfc : Continuous fun z => (f z : End E) := continuous_subtype_val.comp f.continuous
  have hS : ∀ z, ∃ S : End E, star S = S ∧ exp S = star (f z : End E) * f z := by
    intro z
    refine exists_log _ (by rw [star_mul, star_star]) fun v hv => ?_
    change 0 < inner ℝ (star (f z : End E) ((f z : End E) v)) v
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
    have : (f z : End E) v ≠ 0 := by
      intro h
      apply hv
      have h2 := congrArg (fun a : End E => a v) (hinv' z)
      simp only [ContinuousLinearMap.mul_apply, h, map_zero, ContinuousLinearMap.one_apply] at h2
      exact h2.symm
    positivity
  choose S hSs hSe using hS
  have hSn : ∀ z, exp (-S z) = Ring.inverse (f z : End E) * star (Ring.inverse (f z : End E)) := by
    intro z
    have h1 : exp (S z) * (Ring.inverse (f z : End E) * star (Ring.inverse (f z : End E))) = 1 := by
      rw [hSe]
      calc _ = star (f z : End E) * ((f z : End E) * Ring.inverse (f z : End E)) * star (Ring.inverse (f z : End E)) := by noncomm_ring
        _ = 1 := by rw [hinv, mul_one, ← star_mul, hinv', star_one]
    calc exp (-S z) = exp (-S z) * (exp (S z) * _) := by rw [h1, mul_one]
      _ = _ := by rw [← mul_assoc, exp_neg_mul, one_mul]
  have hic : Continuous fun z => Ring.inverse (f z : End E) := by
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨u, hu'⟩ := hu z
    have h1 : ContinuousAt Ring.inverse (f z : End E) := by
      rw [← hu']; exact NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp (f := fun z => (f z : End E)) h1 hfc.continuousAt
  have hP : Continuous fun z => exp (S z) := by
    simp only [hSe]; exact (continuous_star.comp hfc).mul hfc
  have hN : Continuous fun z => exp (-S z) := by
    simp only [hSn]; exact hic.mul (continuous_star.comp hic)
  obtain ⟨R₁, hR₁⟩ := isCompact_univ.exists_bound_of_continuousOn hP.continuousOn
  obtain ⟨R₂, hR₂⟩ := isCompact_univ.exists_bound_of_continuousOn hN.continuousOn
  let R := max 1 (max R₁ R₂)
  have hSb : ∀ z, ‖S z‖ ≤ Real.log R := fun z => norm_sym (hSs z) (le_max_left _ _)
    ((hR₁ z (mem_univ _)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((hR₂ z (mem_univ _)).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let Q : Set (End E) := Metric.closedBall 0 (Real.log R) ∩ {T | star T = T}
  have hQ : IsCompact Q := by
    have : ProperSpace (End E) := FiniteDimensional.proper ℝ (End E)
    exact (isCompact_closedBall _ _).inter_right (isClosed_eq continuous_star continuous_id)
  have hQc : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  have hce : IsClosedEmbedding fun T : Q => exp (T : End E) :=
    (exp_cont.comp continuous_subtype_val).isClosedEmbedding fun T T' h =>
      Subtype.ext (exp_inj_sym T.2.2 T'.2.2 h)
  let S' : I × I → Q := fun z => ⟨S z, by simpa using hSb z, hSs z⟩
  have hSc : Continuous S := by
    have : Continuous S' := hce.continuous_iff.2 hP
    exact continuous_subtype_val.comp this
  have hSd : ∀ z, rho (S z) β = 0 := fun z => der_sym (hSs z) (by
    rw [hSe]; exact mul_mem (hst _ (f z).2) (f z).2)
  have hsm : ∀ (c : ℝ) z, exp (c • S z) ∈ Aut β := fun c z => der_exp (by
    have h1 := der_iff.1 (hSd z)
    exact der_iff.2 fun x y => by simp [h1, smul_add])
  have hS0 : ∀ z ∈ bd, S z = 0 := fun z hz => exp_inj_sym (hSs z) (by simp) (by
    rw [hSe, hf z hz]; simp)
  let g : I × I → End E := fun z => f z * exp ((-(1/2) : ℝ) • S z)
  have hgK : ∀ z, g z ∈ KK β := by
    intro z
    have e1 : star (exp ((-(1/2) : ℝ) • S z)) = exp ((-(1/2) : ℝ) • S z) := by
      rw [star_exp]; simp [hSs]
    have e2 : star (g z) * g z = 1 := by
      have h1 : Commute ((-(1/2) : ℝ) • S z) (S z) := (Commute.refl _).smul_left _
      calc star (g z) * g z = exp ((-(1/2) : ℝ) • S z) * (star (f z : End E) * f z) * exp ((-(1/2) : ℝ) • S z) := by
            simp only [g, star_mul, e1]; noncomm_ring
        _ = exp ((-(1/2) : ℝ) • S z + S z + (-(1/2) : ℝ) • S z) := by
            rw [← hSe, ← exp_add_comm' h1, ← exp_add_comm']
            exact ((Commute.refl _).add_left h1.symm)
        _ = 1 := by
            have : (-(1/2) : ℝ) • S z + S z + (-(1/2) : ℝ) • S z = 0 := by module
            rw [this, exp_zero]
    have e3 : g z ∈ Aut β := mul_mem (f z).2 (hsm _ z)
    obtain ⟨u, hu'⟩ := e3.1
    have e4 : star (g z) = (u⁻¹ : (End E)ˣ) := by
      rw [← hu'] at e2 ⊢; exact Units.eq_inv_of_mul_eq_one_right e2
    exact ⟨e2, by rw [e4, ← hu']; simp, e3⟩
  have hSc' : Continuous fun z => (-(1/2) : ℝ) • S z := hSc.const_smul (-(1/2) : ℝ)
  have hgc : Continuous g := hfc.mul (exp_cont.comp hSc')
  let g' : C(I × I, KK β) := ⟨fun z => ⟨g z, hgK z⟩, hgc.subtype_mk _⟩
  have hg1 : ∀ z ∈ bd, g' z = 1 := fun z hz => Subtype.ext (by simp [g', g, hS0 z hz, hf z hz])
  let j : C(KK β, Aut β) := ⟨fun a => ⟨a, a.2.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have h1 : Ho f (j.comp g') := by
    refine Ho.mk (fun p => ⟨f p.2 * exp ((-(1/2) * (p.1 : ℝ)) • S p.2), mul_mem (f p.2).2 (hsm _ _)⟩) ?_
      (fun z => Subtype.ext (by simp)) (fun z => Subtype.ext (by simp [j, g', g]))
      fun t => ⟨1, fun z hz => Subtype.ext (by simp [hS0 z hz, hf z hz])⟩
    have c1 : Continuous fun p : I × (I × I) => (-(1/2) * (p.1 : ℝ)) • S p.2 := by
      have c2 : Continuous fun p : I × (I × I) => (-(1/2) * (p.1 : ℝ)) := by fun_prop
      exact c2.smul (hSc.comp continuous_snd)
    exact Continuous.subtype_mk ((hfc.comp continuous_snd).mul (exp_cont.comp c1)) _
  have h2 := (cpt_null (kk_cpt β) (kk_IP β) (kk_gap β) g' hg1).map j
  refine h1.trans ?_
  have h3 : j.comp (ContinuousMap.const (I × I) (1 : KK β)) = ContinuousMap.const (I × I) (1 : Aut β) := by exact ContinuousMap.ext fun z => rfl
  rw [h3] at h2; exact h2
end Pi2
end
end

/-! ### Part: Cas -/
section
open Set Filter Topology NormedSpace unitInterval Module

noncomputable section
namespace Pi2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

/-- Lie products. -/
structure IsL (β : Bil E) : Prop where
  alt : ∀ x, ap β x x = 0
  jac : ∀ x y z, ap β x (ap β y z) = ap β (ap β x y) z + ap β y (ap β x z)

lemma IsL.anti {β : Bil E} (h : IsL β) (x y : E) : ap β x y = - ap β y x := by
  have h1 := h.alt (x + y)
  simp only [map_add, ContinuousLinearMap.add_apply, h.alt, zero_add, add_zero] at h1
  exact eq_neg_of_add_eq_zero_right h1

/-- The Killing form. -/
def kil (β : Bil E) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y => LinearMap.trace ℝ E ((ap β x * ap β y : End E) : E →ₗ[ℝ] E))
    (fun x y z => by simp [add_mul]) (fun c x y => by simp)
    (fun x y z => by simp [mul_add]) (fun c x y => by simp)

lemma kil_apply (β : Bil E) (x y : E) :
    kil β x y = LinearMap.trace ℝ E ((ap β x * ap β y : End E) : E →ₗ[ℝ] E) := rfl

lemma kil_symm (β : Bil E) (x y : E) : kil β x y = kil β y x := tr_comm _ _

lemma IsL.ad_br {β : Bil E} (h : IsL β) (x y : E) :
    ap β (ap β x y) = ap β x * ap β y - ap β y * ap β x := by
  ext z
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, h.jac x y z]; abel

lemma IsL.kil_inv {β : Bil E} (h : IsL β) (x y z : E) : kil β (ap β x y) z = - kil β y (ap β x z) := by
  rw [kil_apply, kil_apply, h.ad_br, h.ad_br]
  have e1 : (ap β x * ap β y - ap β y * ap β x) * ap β z = ap β x * (ap β y * ap β z) - ap β y * ap β x * ap β z := by
    noncomm_ring
  have e2 : ap β y * (ap β x * ap β z - ap β z * ap β x) = ap β y * ap β x * ap β z - (ap β y * ap β z) * ap β x := by
    noncomm_ring
  have h1 := tr_comm (ap β x) (ap β y * ap β z)
  rw [e1, e2, ContinuousLinearMap.coe_sub, ContinuousLinearMap.coe_sub, map_sub, map_sub, h1]; ring

/-- Dual bases for the Killing form. -/
lemma casimir {β : Bil E} (h : IsL β) (hn : (kil β).Nondegenerate) :
    ∃ (n : ℕ) (b b' : Fin n → E), (∀ x, ∑ i, ap β (b i) (ap β (b' i) x) = x) ∧
      ∀ (T : E →ₗ[ℝ] E →ₗ[ℝ] E) (z : E), ∑ i, T (ap β z (b i)) (b' i) = - ∑ i, T (b i) (ap β z (b' i)) := by
  classical
  let b := finBasis ℝ E
  let b' := (kil β).dualBasis hn b
  have hl : ∀ i j, kil β (b' i) (b j) = if j = i then 1 else 0 := fun i j =>
    LinearMap.BilinForm.apply_dualBasis_left hn b i j
  have hb : ∀ x, x = ∑ i, kil β (b' i) x • b i := by
    intro x
    have h1 : ∀ i, kil β (b' i) x = b.repr x i := by
      intro i
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      simp only [map_smul, hl, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp
    simp only [h1]; exact (b.sum_repr x).symm
  have hb' : ∀ x, x = ∑ i, kil β x (b i) • b' i := by
    intro x
    have h1 : ∀ i, b'.repr x i = kil β x (b i) := fun i =>
      LinearMap.BilinForm.dualBasis_repr_apply hn b x i
    simp only [← h1]; exact (b'.sum_repr x).symm
  refine ⟨_, b, b', fun x => ?_, fun T z => ?_⟩
  · have h1 : ∀ y, kil β (∑ i, ap β (b i) (ap β (b' i) x)) y = kil β x y := by
      intro y
      have h2 : ∀ i, kil β (ap β (b i) (ap β (b' i) x)) y = kil β (b' i) (ap β x (ap β y (b i))) := by
        intro i
        rw [h.kil_inv, h.anti (b' i) x, h.anti (b i) y, map_neg, map_neg, LinearMap.neg_apply, neg_neg,
          h.kil_inv, neg_neg]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun i _ => h2 i, kil_apply,
        LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
      change _ = b.repr (ap β x (ap β y (b i))) i
      conv_rhs => rw [hb (ap β x (ap β y (b i)))]
      simp [Finsupp.single_apply]
    have h3 : ∀ y, kil β (∑ i, ap β (b i) (ap β (b' i) x) - x) y = 0 := fun y => by
      rw [map_sub, LinearMap.sub_apply, h1, sub_self]
    exact sub_eq_zero.1 (hn.1 _ h3)
  · have e1 : ∀ i, T (ap β z (b i)) (b' i) = ∑ j, kil β (b' j) (ap β z (b i)) • T (b j) (b' i) := by
      intro i
      conv_lhs => rw [hb (ap β z (b i))]
      simp
    have e2 : ∀ i, T (b i) (ap β z (b' i)) = ∑ j, kil β (ap β z (b' i)) (b j) • T (b i) (b' j) := by
      intro i
      conv_lhs => rw [hb' (ap β z (b' i))]
      simp
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_comm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.kil_inv, neg_smul, neg_neg]

/-- **Vanishing of `H²(g, g)`**, bare version. -/
lemma h2_aux {V : Type*} [AddCommGroup V] [Module ℝ V] (B W : V →ₗ[ℝ] V →ₗ[ℝ] V) {n : ℕ} (b b' : Fin n → V)
    (hB : ∀ x y, B x y = - B y x) (hJ : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (hC : ∀ x, ∑ i, B (b i) (B (b' i) x) = x)
    (hI : ∀ (T : V →ₗ[ℝ] V →ₗ[ℝ] V) (z : V), ∑ i, T (B z (b i)) (b' i) = - ∑ i, T (b i) (B z (b' i)))
    (ha : ∀ x y, W x y = - W y x)
    (hw : ∀ x y z, B x (W y z) + W x (B y z) = B (W x y) z + W (B x y) z + (B y (W x z) + W y (B x z)))
    (f : V →ₗ[ℝ] V) (hf : ∀ x, f x = ∑ i, B (b i) (W (b' i) x)) (x y : V) :
    W x y = B (f x) y + B x (f y) - f (B x y) := by
  let T : V → V →ₗ[ℝ] V →ₗ[ℝ] V := fun y => LinearMap.mk₂ ℝ (fun u v => B u (W v y))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
  have i1 : ∑ i, B (B x (b i)) (W (b' i) y) = - ∑ i, B (b i) (W (B x (b' i)) y) := hI (T y) x
  have i2 : ∑ i, B (B y (b i)) (W (b' i) x) = - ∑ i, B (b i) (W (B y (b' i)) x) := hI (T x) y
  have key : ∀ i, B (b i) (B (b' i) (W x y)) + B (b i) (W (b' i) (B x y)) =
      B (B (b i) (W (b' i) x)) y + B x (B (b i) (W (b' i) y)) -
      B (b i) (W (B x (b' i)) y) - B (B x (b i)) (W (b' i) y) +
      B (b i) (W (B y (b' i)) x) + B (B y (b i)) (W (b' i) x) := by
    intro i
    have e1 := congrArg (B (b i)) (hw (b' i) x y)
    simp only [map_add] at e1
    have e2 := hJ (b i) (W (b' i) x) y
    have e3 := hJ (b i) x (W (b' i) y)
    have e4 : W (B (b' i) x) y = - W (B x (b' i)) y := by
      rw [hB (b' i) x, map_neg, LinearMap.neg_apply]
    have e5 : W x (B (b' i) y) = W (B y (b' i)) x := by
      rw [hB (b' i) y, map_neg, ha x, neg_neg]
    have e6 : B (B (b i) x) (W (b' i) y) = - B (B x (b i)) (W (b' i) y) := by
      rw [hB (b i) x, map_neg, LinearMap.neg_apply]
    have e7 : B (W (b' i) x) (B (b i) y) = B (B y (b i)) (W (b' i) x) := by
      rw [hB (b i) y, map_neg, hB (W (b' i) x), neg_neg]
    rw [e4, e5, e2, e3, e6, e7, map_neg] at e1
    rw [e1]; abel
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = Finset.univ) fun i _ => key i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  rw [hC, i1, i2] at hs
  have e8 : B (f x) y = ∑ i, B (B (b i) (W (b' i) x)) y := by rw [hf, map_sum, LinearMap.sum_apply]
  have e9 : B x (f y) = ∑ i, B x (B (b i) (W (b' i) y)) := by rw [hf, map_sum]
  rw [← hf (B x y), ← e8, ← e9] at hs
  rw [eq_sub_iff_add_eq, hs]; abel

/-- A product as a bare bilinear map. -/
def lb (β : Bil E) : E →ₗ[ℝ] E →ₗ[ℝ] E :=
  LinearMap.mk₂ ℝ (fun x y => ap β x y) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

/-- **Vanishing of `H²(g, g)`.** -/
lemma h2_zero {β : Bil E} (h : IsL β) (hn : (kil β).Nondegenerate) (w : Bil E)
    (ha : ∀ x y, ap w x y = - ap w y x)
    (hw : ∀ x y z, ap β x (ap w y z) + ap w x (ap β y z) = ap β (ap w x y) z + ap w (ap β x y) z +
      (ap β y (ap w x z) + ap w y (ap β x z))) : ∃ f : End E, rho f β = w := by
  obtain ⟨n, b, b', hC, hI⟩ := casimir h hn
  let f : E →ₗ[ℝ] E := ∑ i, (lb β (b i)) ∘ₗ (lb w (b' i))
  have hf : ∀ x, f x = ∑ i, lb β (b i) (lb w (b' i) x) := fun x => by
    simp [f, LinearMap.sum_apply]
  refine ⟨-LinearMap.toContinuousLinearMap f, Bil.ext fun x y => ?_⟩
  have h9 : ap w x y = ap β (f x) y + ap β x (f y) - f (ap β x y) :=
    h2_aux (lb β) (lb w) b b' h.anti h.jac hC hI ha hw f hf x y
  rw [rho_apply]
  simp only [ContinuousLinearMap.neg_apply, map_neg, LinearMap.coe_toContinuousLinearMap']
  rw [h9]; abel
end Pi2
end
end

/-! ### Part: Rig -/
section
open Set Filter Topology NormedSpace unitInterval Module

noncomputable section
namespace Pi2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

/-- Isomorphic products. -/
def Eqv (β γ : Bil E) : Prop := ∃ g g' : End E, g * g' = 1 ∧ g' * g = 1 ∧
  ∀ x y, g (ap β x y) = ap γ (g x) (g y)

lemma Eqv.symm {β γ : Bil E} (h : Eqv β γ) : Eqv γ β := by
  obtain ⟨g, g', h1, h2, h3⟩ := h
  have h4 : ∀ v, g (g' v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, h1]; rfl
  have h5 : ∀ v, g' (g v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, h2]; rfl
  exact ⟨g', g, h2, h1, fun x y => by
    have := h3 (g' x) (g' y); rw [h4, h4] at this; rw [← this, h5]⟩

lemma Eqv.trans {β γ δ : Bil E} (h : Eqv β γ) (k : Eqv γ δ) : Eqv β δ := by
  obtain ⟨g, g', h1, h2, h3⟩ := h
  obtain ⟨a, a', k1, k2, k3⟩ := k
  refine ⟨a * g, g' * a', ?_, ?_, fun x y => ?_⟩
  · calc a * g * (g' * a') = a * (g * g') * a' := by noncomm_ring
      _ = 1 := by rw [h1, mul_one, k1]
  · calc g' * a' * (a * g) = g' * (a' * a) * g := by noncomm_ring
      _ = 1 := by rw [k2, mul_one, h2]
  · simp only [ContinuousLinearMap.mul_apply, h3, k3]

lemma Eqv.isL {β γ : Bil E} (h : Eqv β γ) (hL : IsL β) : IsL γ := by
  obtain ⟨g, g', h1, h2, h3⟩ := h
  have h4 : ∀ v, g (g' v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, h1]; rfl
  refine ⟨fun x => ?_, fun x y z => ?_⟩
  · rw [← h4 x, ← h3, hL.alt, map_zero]
  · rw [← h4 x, ← h4 y, ← h4 z]
    simp only [← h3]; rw [hL.jac, map_add]

lemma exp_eqv (X : End E) (β : Bil E) : Eqv β (exp (rho X) β) :=
  ⟨exp X, exp (-X), exp_mul_neg X, exp_neg_mul X, fun x y => (exp_rho X β x y).symm⟩

lemma evc {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Continuous fun p : (F →L[ℝ] G →L[ℝ] H) × F × G => p.1 p.2.1 p.2.2 := by
  have h1 : Continuous fun p : (F →L[ℝ] G →L[ℝ] H) × F × G => p.1 p.2.1 :=
    continuous_fst.clm_apply (continuous_fst.comp continuous_snd)
  exact h1.clm_apply (continuous_snd.comp continuous_snd)

lemma ap_joint : Continuous fun p : Bil E × E × E => ap p.1 p.2.1 p.2.2 :=
  evc (F := E) (G := E) (H := E)

lemma evt {F G H ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {l : Filter ι} {γ : ι → F →L[ℝ] G →L[ℝ] H}
    {u : ι → F} {v : ι → G} {γ₀ : F →L[ℝ] G →L[ℝ] H} {u₀ : F} {v₀ : G}
    (h : Tendsto γ l (𝓝 γ₀)) (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => γ i (u i) (v i)) l (𝓝 (γ₀ u₀ v₀)) := by
  have h1 : Tendsto (fun i => (γ i, u i, v i)) l (𝓝 (γ₀, u₀, v₀)) := h.prodMk_nhds (hu.prodMk_nhds hv)
  exact ((evc (F := F) (G := G) (H := H)).tendsto (γ₀, u₀, v₀)).comp h1

lemma ap_tendsto {ι : Type*} {l : Filter ι} {γ : ι → Bil E} {u v : ι → E} {γ₀ : Bil E} {u₀ v₀ : E}
    (h : Tendsto γ l (𝓝 γ₀)) (hu : Tendsto u l (𝓝 u₀)) (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => ap (γ i) (u i) (v i)) l (𝓝 (ap γ₀ u₀ v₀)) := by
  have h1 : Tendsto (fun i => ap (γ i)) l (𝓝 (ap γ₀)) := h
  exact evt (F := E) (G := E) (H := E) h1 hu hv

/-- `rho` as a linear map. -/
def rhoL : End E →L[ℝ] (Bil E →L[ℝ] Bil E) := LinearMap.toContinuousLinearMap
  { toFun := rho
    map_add' := fun X Y => ContinuousLinearMap.ext fun β => Bil.ext fun x y => by simp; abel
    map_smul' := fun c X => ContinuousLinearMap.ext fun β => Bil.ext fun x y => by simp [smul_sub] }

lemma rhoL_apply (X : End E) : rhoL X = rho X := rfl

/-- Linear part of the Jacobi identity of `ν + w`. -/
def J2 (ν w : Bil E) (x y z : E) : E := ap ν x (ap w y z) + ap w x (ap ν y z) -
  (ap ν (ap w x y) z + ap w (ap ν x y) z + (ap ν y (ap w x z) + ap w y (ap ν x z)))

/-- Quadratic part of the Jacobi identity. -/
def J3 (w : Bil E) (x y z : E) : E := ap w x (ap w y z) - (ap w (ap w x y) z + ap w y (ap w x z))

/-- Nearby Lie products in a slice are equal to `ν`. -/
lemma slice {ν : Bil E} (h : IsL ν) (hn : (kil ν).Nondegenerate) (W : Submodule ℝ (Bil E))
    (hW : ∀ w ∈ W, ∀ f : End E, rho f ν = w → w = 0) :
    ∃ ε > 0, ∀ w ∈ W, ‖w‖ < ε → IsL (ν + w) → w = 0 := by
  by_contra! hc
  have hc' : ∀ n : ℕ, ∃ w ∈ W, ‖w‖ < 1 / ((n : ℝ) + 1) ∧ IsL (ν + w) ∧ w ≠ 0 := fun n => by
    obtain ⟨w, h1, h2, h3, h4⟩ := hc (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨w, h1, h2, h3, h4⟩
  choose w hwW hwn hwL hw0 using hc'
  have hn0 : ∀ n, ‖w n‖ ≠ 0 := fun n => norm_ne_zero_iff.2 (hw0 n)
  let u : ℕ → Bil E := fun n => ‖w n‖⁻¹ • w n
  have hu : ∀ n, u n ∈ Metric.sphere (0 : Bil E) 1 := fun n => by
    simp [u, norm_smul, inv_mul_cancel₀ (hn0 n)]
  have hwu : ∀ n, w n = ‖w n‖ • u n := fun n => by
    simp only [u]; rw [smul_smul, mul_inv_cancel₀ (hn0 n), one_smul]
  have : ProperSpace (Bil E) := FiniteDimensional.proper ℝ (Bil E)
  obtain ⟨v, hv, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Bil E) 1).tendsto_subseq hu
  have hc0 : Tendsto (fun n => ‖w (φ n)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖w n‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) (fun n => (hwn n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    exact h1.comp hφ.tendsto_atTop
  have hvW : v ∈ W := W.closed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall fun n => W.smul_mem _ (hwW _))
  have hanti : ∀ x y, ap v x y = - ap v y x := by
    intro x y
    have h1 : ∀ n, ap (u n) x y = - ap (u n) y x := by
      intro n
      have h2 := (hwL n).anti x y
      simp only [map_add, ContinuousLinearMap.add_apply, neg_add] at h2
      rw [h.anti x y] at h2
      have h3 := add_left_cancel h2
      simp only [u, map_smul, ContinuousLinearMap.smul_apply, h3, smul_neg]
    exact tendsto_nhds_unique (ap_tendsto hlim tendsto_const_nhds tendsto_const_nhds)
      (((ap_tendsto hlim tendsto_const_nhds tendsto_const_nhds).neg).congr fun n => (h1 _).symm)
  have hJ : ∀ x y z, J2 ν v x y z = 0 := by
    intro x y z
    have h1 : ∀ n, J2 ν (u n) x y z + ‖w n‖ • J3 (u n) x y z = 0 := by
      intro n
      have h2 := (hwL n).jac x y z
      have h3 := h.jac x y z
      have h4 : J2 ν (w n) x y z + J3 (w n) x y z = 0 := by
        simp only [map_add, ContinuousLinearMap.add_apply] at h2
        rw [h3] at h2
        simp only [J2, J3]
        rw [← sub_eq_zero] at h2
        rw [← h2]; abel
      rw [hwu n] at h4
      have h5 : J2 ν (‖w n‖ • u n) x y z + J3 (‖w n‖ • u n) x y z =
          ‖w n‖ • (J2 ν (u n) x y z + ‖w n‖ • J3 (u n) x y z) := by
        simp only [J2, J3, map_smul, ContinuousLinearMap.smul_apply, smul_add, smul_sub]
      rw [h5] at h4
      exact (smul_eq_zero.1 h4).resolve_left (hn0 n)
    have t1 : Tendsto (fun n => J2 ν (u (φ n)) x y z) atTop (𝓝 (J2 ν v x y z)) := by
      have a : ∀ p q : E, Tendsto (fun n => ap (u (φ n)) p q) atTop (𝓝 (ap v p q)) := fun p q =>
        ap_tendsto hlim tendsto_const_nhds tendsto_const_nhds
      have b : ∀ (p : E) {r : ℕ → E} {r₀ : E}, Tendsto r atTop (𝓝 r₀) →
          Tendsto (fun n => ap ν p (r n)) atTop (𝓝 (ap ν p r₀)) := fun p _ _ hr =>
        ap_tendsto tendsto_const_nhds tendsto_const_nhds hr
      have c : ∀ (p : E) {r : ℕ → E} {r₀ : E}, Tendsto r atTop (𝓝 r₀) →
          Tendsto (fun n => ap ν (r n) p) atTop (𝓝 (ap ν r₀ p)) := fun p _ _ hr =>
        ap_tendsto tendsto_const_nhds hr tendsto_const_nhds
      exact ((b x (a y z)).add (a x _)).sub (((c z (a x y)).add (a _ z)).add ((b y (a x z)).add (a y _)))
    have t2 : Tendsto (fun n => J3 (u (φ n)) x y z) atTop (𝓝 (J3 v x y z)) := by
      have a : ∀ p q : E, Tendsto (fun n => ap (u (φ n)) p q) atTop (𝓝 (ap v p q)) := fun p q =>
        ap_tendsto hlim tendsto_const_nhds tendsto_const_nhds
      exact (ap_tendsto hlim tendsto_const_nhds (a y z)).sub
        ((ap_tendsto hlim (a x y) tendsto_const_nhds).add (ap_tendsto hlim tendsto_const_nhds (a x z)))
    have t3 := t1.add (hc0.smul t2)
    simp only [zero_smul, add_zero] at t3
    exact tendsto_nhds_unique t3 (tendsto_const_nhds.congr fun n => (h1 _).symm)
  obtain ⟨f, hf⟩ := h2_zero h hn v hanti fun x y z => sub_eq_zero.1 (hJ x y z)
  have h0 := hW v hvW f hf
  rw [h0] at hv; simp at hv

/-- **Rigidity** of Lie products with nondegenerate Killing form. -/
theorem rigid {ν : Bil E} (h : IsL ν) (hn : (kil ν).Nondegenerate) :
    ∀ᶠ γ in 𝓝 ν, IsL γ → Eqv ν γ := by
  let d : End E →L[ℝ] Bil E := (ContinuousLinearMap.apply ℝ (Bil E) ν).comp rhoL
  have hd : ∀ f, d f = rho f ν := fun f => rfl
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (d : End E →ₗ[ℝ] Bil E))
  obtain ⟨ε, hε, hs⟩ := slice h hn W fun w hw f hf => by
    have h1 : w ∈ LinearMap.range (d : End E →ₗ[ℝ] Bil E) ⊓ W := ⟨⟨f, hf⟩, hw⟩
    rw [hW.inf_eq_bot] at h1; exact (Submodule.mem_bot ℝ).1 h1
  let F : End E × W → Bil E := fun p => exp (rhoL p.1) (ν + (p.2 : Bil E))
  have hF : HasStrictFDerivAt F (d.coprod W.subtypeL) 0 := by
    have a1 : HasStrictFDerivAt (fun p : End E × W => exp (rhoL p.1))
        (rhoL.comp (ContinuousLinearMap.fst ℝ (End E) W)) 0 := by
      have a2 : HasStrictFDerivAt (exp : (Bil E →L[ℝ] Bil E) → _) (1 : (Bil E →L[ℝ] Bil E) →L[ℝ] _)
          ((rhoL.comp (ContinuousLinearMap.fst ℝ (End E) W)) 0) := by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Bil E →L[ℝ] Bil E)
      exact a2.comp (0 : End E × W) (rhoL.comp (ContinuousLinearMap.fst ℝ (End E) W)).hasStrictFDerivAt
    have a3 : HasStrictFDerivAt (fun p : End E × W => ν + (p.2 : Bil E))
        (W.subtypeL.comp (ContinuousLinearMap.snd ℝ (End E) W)) 0 :=
      (W.subtypeL.comp (ContinuousLinearMap.snd ℝ (End E) W)).hasStrictFDerivAt.const_add ν
    refine (a1.clm_apply a3).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun p => ?_
    have e0 : rho (0 : End E) = 0 := by rw [← rhoL_apply, map_zero]
    simp [hd, rhoL_apply, e0, add_comm]
  have hsur : (d.coprod W.subtypeL : End E × W →L[ℝ] Bil E).range = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, ⟨f, hf⟩, z, hz, e⟩ := Submodule.mem_sup.1 (hW.sup_eq_top ▸ Submodule.mem_top :
      x ∈ LinearMap.range (d : End E →ₗ[ℝ] Bil E) ⊔ W)
    refine ⟨(f, ⟨z, hz⟩), ?_⟩
    rw [← e, ← hf]; simp
  have hmap : map F (𝓝 0) = 𝓝 (F 0) := HasStrictFDerivAt.map_nhds_eq_of_surj (f := F) hF hsur
  have hF0 : F 0 = ν := by simp [F]
  have hN : {p : End E × W | ‖(p.2 : Bil E)‖ < ε} ∈ 𝓝 (0 : End E × W) := by
    have h1 : Continuous fun p : End E × W => ‖(p.2 : Bil E)‖ :=
      (continuous_subtype_val.comp continuous_snd).norm
    exact (isOpen_lt h1 continuous_const).mem_nhds (by simpa using hε)
  have hI := image_mem_map (m := F) hN
  rw [hmap, hF0] at hI
  filter_upwards [hI] with γ ⟨p, hp, hpγ⟩ hγ
  have h1 : Eqv (ν + (p.2 : Bil E)) γ := by rw [← hpγ]; exact exp_eqv _ _
  have h2 := hs _ p.2.2 hp (h1.symm.isL hγ)
  rw [h2, add_zero] at h1
  exact h1
end Pi2
end
end

/-! ### Part: Min -/
section
open Set Filter Topology NormedSpace unitInterval Module

noncomputable section
namespace Pi2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

/-- A fixed orthonormal basis. -/
def bb (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    OrthonormalBasis (Fin (finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E

/-- Hilbert-Schmidt inner product on products. -/
def ip (β γ : Bil E) : ℝ := ∑ i, ∑ j, inner ℝ (ap β (bb E i) (bb E j)) (ap γ (bb E i) (bb E j))

lemma ip_add (β β' γ : Bil E) : ip (β + β') γ = ip β γ + ip β' γ := by
  simp only [ip, map_add, ContinuousLinearMap.add_apply, inner_add_left, Finset.sum_add_distrib]

lemma ip_zero (γ : Bil E) : ip 0 γ = 0 := by simp [ip]

lemma ip_comm (β γ : Bil E) : ip β γ = ip γ β := by
  simp only [ip, real_inner_comm]

lemma ip_self (β : Bil E) : ip β β = ∑ i, ∑ j, ‖ap β (bb E i) (bb E j)‖ ^ 2 := by
  simp only [ip, real_inner_self_eq_norm_sq]

lemma ip_nonneg (β : Bil E) : 0 ≤ ip β β := by rw [ip_self]; positivity

lemma ip_eq_zero {β : Bil E} (h : ip β β = 0) : β = 0 := by
  rw [ip_self] at h
  have h1 : ∀ i j, ap β (bb E i) (bb E j) = 0 := by
    intro i j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h i (Finset.mem_univ _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h2 j (Finset.mem_univ _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  have h4 : ap β = 0 := by
    refine ContinuousLinearMap.coe_injective ((bb E).toBasis.ext fun i => ?_)
    refine ContinuousLinearMap.coe_injective ((bb E).toBasis.ext fun j => ?_)
    simpa using h1 i j
  exact h4

lemma swap_sum (Φ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (D : End E) :
    ∑ i, Φ (D (bb E i)) (bb E i) = ∑ i, Φ (bb E i) (star D (bb E i)) := by
  have h1 : ∀ i, Φ (D (bb E i)) (bb E i) = ∑ k, inner ℝ (bb E k) (D (bb E i)) * Φ (bb E k) (bb E i) := by
    intro i
    conv_lhs => rw [← (bb E).sum_repr (D (bb E i))]
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, OrthonormalBasis.repr_apply_apply]
  have h2 : ∀ i, Φ (bb E i) (star D (bb E i)) =
      ∑ k, inner ℝ (bb E k) (star D (bb E i)) * Φ (bb E i) (bb E k) := by
    intro i
    conv_lhs => rw [← (bb E).sum_repr (star D (bb E i))]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, OrthonormalBasis.repr_apply_apply]
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

lemma ip_rho (D : End E) (β γ : Bil E) : ip (rho D β) γ = ip β (rho (star D) γ) := by
  have h1 : ∀ j, ∑ i, inner ℝ (ap β (D (bb E i)) (bb E j)) (ap γ (bb E i) (bb E j)) =
      ∑ i, inner ℝ (ap β (bb E i) (bb E j)) (ap γ (star D (bb E i)) (bb E j)) := fun j =>
    swap_sum (LinearMap.mk₂ ℝ (fun u v => inner ℝ (ap β u (bb E j)) (ap γ v (bb E j)))
      (fun _ _ _ => by simp [inner_add_left]) (fun _ _ _ => by simp [inner_smul_left])
      (fun _ _ _ => by simp [inner_add_right]) (fun _ _ _ => by simp [inner_smul_right])) D
  have h2 : ∀ i, ∑ j, inner ℝ (ap β (bb E i) (D (bb E j))) (ap γ (bb E i) (bb E j)) =
      ∑ j, inner ℝ (ap β (bb E i) (bb E j)) (ap γ (bb E i) (star D (bb E j))) := fun i =>
    swap_sum (LinearMap.mk₂ ℝ (fun u v => inner ℝ (ap β (bb E i) u) (ap γ (bb E i) v))
      (fun _ _ _ => by simp [inner_add_left]) (fun _ _ _ => by simp [inner_smul_left])
      (fun _ _ _ => by simp [inner_add_right]) (fun _ _ _ => by simp [inner_smul_right])) D
  have h3 : ∀ u v : E, inner ℝ (D u) v = inner ℝ u (star D v) := fun u v => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp only [ip, rho_apply, inner_sub_left, inner_sub_right, Finset.sum_sub_distrib, h3]
  congr 1
  · congr 1
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  · exact Finset.sum_congr rfl fun i _ => h2 i

lemma rho_comm (D D' : End E) (β : Bil E) :
    rho D (rho D' β) = rho (D * D' - D' * D) β + rho D' (rho D β) := by
  refine Bil.ext fun x y => ?_
  simp only [map_add, ContinuousLinearMap.add_apply, rho_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.mul_apply, map_sub]
  abel

lemma ip_cont : Continuous fun β : Bil E => ip β β := by
  have h : ∀ i j, Continuous fun β : Bil E => ap β (bb E i) (bb E j) := fun i j => by
    have h1 : Continuous fun β : Bil E => (β, (bb E i, bb E j)) := continuous_id.prodMk continuous_const
    exact ap_joint.comp h1
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (h i j).inner (h i j)

lemma ip_smul (c : ℝ) (β : Bil E) : ip (c • β) (c • β) = c ^ 2 * ip β β := by
  simp only [ip_self, map_smul, ContinuousLinearMap.smul_apply, norm_smul, mul_pow, Finset.mul_sum,
    Real.norm_eq_abs, sq_abs]

lemma ip_min {O : Set (Bil E)} (hO : IsClosed O) (hne : O.Nonempty) :
    ∃ ν ∈ O, ∀ γ ∈ O, ip ν ν ≤ ip γ γ := by
  have : ProperSpace (Bil E) := FiniteDimensional.proper ℝ (Bil E)
  obtain ⟨m, hm, hb⟩ : ∃ m > 0, ∀ β : Bil E, m * ‖β‖ ^ 2 ≤ ip β β := by
    rcases (Metric.sphere (0 : Bil E) 1).eq_empty_or_nonempty with he | hs
    · refine ⟨1, one_pos, fun β => ?_⟩
      by_cases h0 : β = 0
      · subst h0; simp [ip_zero]
      · exfalso
        have : ‖β‖⁻¹ • β ∈ Metric.sphere (0 : Bil E) 1 := by
          simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
        rw [he] at this; exact this
    obtain ⟨β₀, h0, hmin⟩ := (isCompact_sphere (0 : Bil E) 1).exists_isMinOn hs ip_cont.continuousOn
    have hp : 0 < ip β₀ β₀ := lt_of_le_of_ne (ip_nonneg _) fun h => by
      have := ip_eq_zero h.symm; rw [this] at h0; simp at h0
    refine ⟨_, hp, fun β => ?_⟩
    by_cases h1 : β = 0
    · subst h1; simp [ip_zero]
    have hn := norm_ne_zero_iff.2 h1
    have h2 : ip β₀ β₀ ≤ ip (‖β‖⁻¹ • β) (‖β‖⁻¹ • β) := hmin (by
      simp [norm_smul, inv_mul_cancel₀ hn])
    rw [ip_smul] at h2
    calc ip β₀ β₀ * ‖β‖ ^ 2 ≤ (‖β‖⁻¹ ^ 2 * ip β β) * ‖β‖ ^ 2 := by gcongr
      _ = ip β β := by field_simp
  obtain ⟨γ₀, hγ₀⟩ := hne
  let R := Real.sqrt (ip γ₀ γ₀ / m)
  have hR : ∀ β : Bil E, ip β β ≤ ip γ₀ γ₀ → ‖β‖ ≤ R := by
    intro β h
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hm]; linarith [hb β]
  obtain ⟨ν, hν, hmin⟩ := ((isCompact_closedBall (0 : Bil E) R).inter_left hO).exists_isMinOn
    ⟨γ₀, hγ₀, by simpa using hR γ₀ le_rfl⟩ ip_cont.continuousOn
  refine ⟨ν, hν.1, fun γ hγ => ?_⟩
  by_cases h : ip γ γ ≤ ip γ₀ γ₀
  · exact hmin ⟨hγ, by simpa using hR γ h⟩
  · exact (hmin ⟨hγ₀, by simpa using hR γ₀ le_rfl⟩).trans (not_le.1 h).le

/-- The orbit of a product under operators of determinant one. -/
def Orb (β : Bil E) : Set (Bil E) := {γ | ∃ g g' : End E, g * g' = 1 ∧ g' * g = 1 ∧
  LinearMap.det (g : E →ₗ[ℝ] E) = 1 ∧ ∀ x y, g (ap β x y) = ap γ (g x) (g y)}

lemma det_exp_sym {S : End E} (hS : star S = S) (ht : LinearMap.trace ℝ E (S : E →ₗ[ℝ] E) = 0) :
    LinearMap.det ((exp S : End E) : E →ₗ[ℝ] E) = 1 := by
  obtain ⟨b, c, hb⟩ := eig_basis hS
  have h1 : LinearMap.toMatrix b.toBasis b.toBasis ((exp S : End E) : E →ₗ[ℝ] E) =
      Matrix.diagonal fun i => Real.exp (c i) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
      exp_eig (hb j), Matrix.diagonal_apply]
    simp only [map_smul, OrthonormalBasis.coe_toBasis_repr_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [OrthonormalBasis.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h2 : LinearMap.trace ℝ E (S : E →ₗ[ℝ] E) = ∑ i, c i := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.coe_coe, hb, inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    simp
  rw [← LinearMap.det_toMatrix b.toBasis, h1, Matrix.det_diagonal, ← Real.exp_sum, ← h2, ht, Real.exp_zero]

/-- **Minimal vectors**: derivations of a product of least norm are closed under transposes. -/
theorem min_star (β : Bil E) : ∃ ν ∈ closure (Orb β), ∀ D : End E, rho D ν = 0 → rho (star D) ν = 0 := by
  obtain ⟨ν, hν, hmin⟩ := ip_min (isClosed_closure (s := Orb β))
    ⟨β, subset_closure ⟨1, 1, by simp, by simp, by simp, fun _ _ => rfl⟩⟩
  refine ⟨ν, hν, fun D hD => ?_⟩
  let S := D * star D - star D * D
  have hS : star S = S := by simp [S]
  have hSt : LinearMap.trace ℝ E (S : E →ₗ[ℝ] E) = 0 := by
    have := tr_comm D (star D)
    simp only [S, ContinuousLinearMap.coe_sub, map_sub, this, sub_self]
  have hmaps : ∀ t : ℝ, exp (rho (t • S)) ν ∈ closure (Orb β) := by
    intro t
    refine map_mem_closure (exp (rho (t • S))).continuous hν ?_
    rintro γ ⟨g, g', h1, h2, h3, h4⟩
    refine ⟨exp (t • S) * g, g' * exp (-(t • S)), ?_, ?_, ?_, fun x y => ?_⟩
    · calc _ = exp (t • S) * (g * g') * exp (-(t • S)) := by noncomm_ring
        _ = 1 := by rw [h1, mul_one, exp_mul_neg]
    · calc _ = g' * (exp (-(t • S)) * exp (t • S)) * g := by noncomm_ring
        _ = 1 := by rw [exp_neg_mul, mul_one, h2]
    · have h5 : LinearMap.det ((exp (t • S) : End E) : E →ₗ[ℝ] E) = 1 :=
        det_exp_sym (by simp [hS]) (by simp [hSt])
      change LinearMap.det (((exp (t • S) : End E) : E →ₗ[ℝ] E) * (g : E →ₗ[ℝ] E)) = 1
      rw [map_mul, h5, h3, one_mul]
    · simp only [ContinuousLinearMap.mul_apply, h4, exp_rho]
  let γ : ℝ → Bil E := fun t => exp (t • rho S) ν
  have hγm : ∀ t, γ t ∈ closure (Orb β) := fun t => by
    have := hmaps t
    rwa [← rhoL_apply, map_smul] at this
  have hγ0 : γ 0 = ν := by simp [γ]
  have hγ : HasDerivAt γ (rho S ν) 0 := by
    have := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (rho S) (0:ℝ)).clm_apply (hasDerivAt_const (0:ℝ) ν)
    simpa using this
  have hφ : HasDerivAt (fun t => ip (γ t) (γ t)) (∑ i, ∑ j,
      (inner ℝ (ap ν (bb E i) (bb E j)) (ap (rho S ν) (bb E i) (bb E j)) +
        inner ℝ (ap (rho S ν) (bb E i) (bb E j)) (ap ν (bb E i) (bb E j)))) 0 := by
    have h1 : ∀ i j, HasDerivAt (fun t => ap (γ t) (bb E i) (bb E j))
        (ap (rho S ν) (bb E i) (bb E j)) 0 := fun i j => by
      have := apD hγ (hasDerivAt_const (0:ℝ) (bb E i)) (hasDerivAt_const (0:ℝ) (bb E j))
      simpa using this
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have := (h1 i j).inner ℝ (h1 i j)
    rwa [hγ0] at this
  have h0 : IsLocalMin (fun t => ip (γ t) (γ t)) 0 :=
    Eventually.of_forall fun t => by simp only [hγ0]; exact hmin _ (hγm t)
  have h1 := h0.hasDerivAt_eq_zero hφ
  have h2 : ip (rho S ν) ν = 0 := by
    simp only [Finset.sum_add_distrib] at h1
    have h3 : ip ν (rho S ν) + ip (rho S ν) ν = 0 := h1
    rw [ip_comm ν] at h3; linarith
  refine ip_eq_zero ?_
  have h3 : ip (rho D (rho (star D) ν)) ν = ip (rho (star D) ν) (rho (star D) ν) := ip_rho _ _ _
  rw [← h3, rho_comm, hD, map_zero, add_zero]
  exact h2
end Pi2
end
end

/-! ### Part: Cartan -/
section
open Set Filter Topology NormedSpace unitInterval Module

noncomputable section
namespace Pi2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

lemma ap2_cont (x y z : E) : Continuous fun γ : Bil E => ap γ x (ap γ y z) := by
  have h0 : Continuous fun γ : Bil E => (γ, (y, z)) := continuous_id.prodMk continuous_const
  have h1 : Continuous fun γ : Bil E => ap γ y z := ap_joint.comp h0
  have h2 : Continuous fun γ : Bil E => (γ, (x, ap γ y z)) := continuous_id.prodMk (continuous_const.prodMk h1)
  exact ap_joint.comp h2

lemma ap2_cont' (x y z : E) : Continuous fun γ : Bil E => ap γ (ap γ x y) z := by
  have h0 : Continuous fun γ : Bil E => (γ, (x, y)) := continuous_id.prodMk continuous_const
  have h1 : Continuous fun γ : Bil E => ap γ x y := ap_joint.comp h0
  have h2 : Continuous fun γ : Bil E => (γ, (ap γ x y, z)) := continuous_id.prodMk (h1.prodMk continuous_const)
  exact ap_joint.comp h2

lemma isL_closed : IsClosed {γ : Bil E | IsL γ} := by
  have : {γ : Bil E | IsL γ} = (⋂ x, {γ | ap γ x x = 0}) ∩
      ⋂ x, ⋂ y, ⋂ z, {γ | ap γ x (ap γ y z) = ap γ (ap γ x y) z + ap γ y (ap γ x z)} := by
    ext γ
    simp only [mem_inter_iff, mem_iInter, mem_setOf_eq]
    exact ⟨fun h => ⟨h.alt, h.jac⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [this]
  refine (isClosed_iInter fun x => isClosed_eq ?_ continuous_const).inter
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_eq (ap2_cont x y z) ((ap2_cont' x y z).add (ap2_cont y x z)))
  have h0 : Continuous fun γ : Bil E => (γ, (x, x)) := continuous_id.prodMk continuous_const
  exact ap_joint.comp h0

lemma kil_sum (γ : Bil E) (x y : E) :
    kil γ x y = ∑ i, inner ℝ (bb E i) (ap γ x (ap γ y (bb E i))) := by
  rw [kil_apply, LinearMap.trace_eq_sum_inner _ (bb E)]; rfl

lemma kil_eqv {β γ : Bil E} {g g' : End E} (h1 : g * g' = 1) (h2 : g' * g = 1)
    (h3 : ∀ x y, g (ap β x y) = ap γ (g x) (g y)) (x y : E) : kil β x y = kil γ (g x) (g y) := by
  have h4 : ∀ v, g (g' v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, h1]; rfl
  have h5 : ∀ x, ap γ (g x) = g * ap β x * g' := fun x => by
    ext v; simp only [ContinuousLinearMap.mul_apply, h3, h4]
  rw [kil_apply, kil_apply, h5, h5]
  have e : g * ap β x * g' * (g * ap β y * g') = g * (ap β x * ap β y * g') := by
    calc _ = g * ap β x * (g' * g) * ap β y * g' := by noncomm_ring
      _ = _ := by rw [h2]; noncomm_ring
  have e2 : ap β x * ap β y * g' * g = ap β x * ap β y := by rw [mul_assoc, h2, mul_one]
  rw [e, tr_comm g, e2]

/-- Discriminant of the Killing form. -/
def disc (γ : Bil E) : ℝ := (LinearMap.BilinForm.toMatrix (bb E).toBasis (kil γ)).det

lemma disc_cont : Continuous (disc : Bil E → ℝ) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [LinearMap.BilinForm.toMatrix_apply, kil_sum]
  exact continuous_finsetSum _ fun k _ => continuous_const.inner (ap2_cont _ _ _)

lemma disc_orb {β γ : Bil E} (h : γ ∈ Orb β) : disc γ = disc β := by
  obtain ⟨g, g', h1, h2, h3, h4⟩ := h
  have h5 : kil β = (kil γ).comp (g : E →ₗ[ℝ] E) (g : E →ₗ[ℝ] E) := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    exact kil_eqv h1 h2 h4 x y
  rw [disc, disc, h5, LinearMap.BilinForm.toMatrix_comp (bb E).toBasis (bb E).toBasis, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix, h3]; simp

lemma nd_iff (γ : Bil E) : (kil γ).Nondegenerate ↔ disc γ ≠ 0 :=
  LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (bb E).toBasis

lemma ad_inj {ν : Bil E} (hn : (kil ν).Nondegenerate) {x y : E} (h : ap ν x = ap ν y) : x = y := by
  rw [← sub_eq_zero]
  refine hn.1 _ fun z => ?_
  rw [kil_apply, map_sub, h, sub_self, zero_mul]; simp

lemma IsL.ad_der {ν : Bil E} (h : IsL ν) (x : E) : rho (ap ν x) ν = 0 :=
  der_iff.2 fun y z => h.jac x y z

/-- Derivations are inner. -/
lemma der_inner {ν : Bil E} (h : IsL ν) (hn : (kil ν).Nondegenerate) {D : End E}
    (hD : rho D ν = 0) : ∃ d, ap ν d = D := by
  let φ : E →ₗ[ℝ] ℝ :=
    { toFun := fun y => LinearMap.trace ℝ E ((D * ap ν y : End E) : E →ₗ[ℝ] E)
      map_add' := fun x y => by simp [mul_add]
      map_smul' := fun c x => by simp }
  obtain ⟨d, hd⟩ := (LinearMap.BilinForm.toDual (kil ν) hn).surjective φ
  refine ⟨d, ?_⟩
  have hX : ∀ y, LinearMap.trace ℝ E (((D - ap ν d) * ap ν y : End E) : E →ₗ[ℝ] E) = 0 := by
    intro y
    have h1 : kil ν d y = φ y := by rw [← hd]; rfl
    rw [sub_mul, ContinuousLinearMap.coe_sub, map_sub, sub_eq_zero]
    exact h1.symm
  set X := D - ap ν d with hXd
  have hXder : ∀ x y, X (ap ν x y) = ap ν (X x) y + ap ν x (X y) := fun x y => by
    have h1 := der_iff.1 hD x y
    have h2 := h.jac d x y
    simp only [hXd, ContinuousLinearMap.sub_apply, h1, h2, map_sub]; abel
  have hX0 : X = 0 := by
    ext x
    refine hn.1 _ fun y => ?_
    have h1 : ap ν (X x) = X * ap ν x - ap ν x * X := by
      ext v; simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, hXder]; abel
    have h2 := hX (ap ν x y)
    rw [h.ad_br] at h2
    rw [kil_apply, h1]
    have e1 : (X * ap ν x - ap ν x * X) * ap ν y = X * ap ν x * ap ν y - ap ν x * (X * ap ν y) := by
      noncomm_ring
    have e2 : X * (ap ν x * ap ν y - ap ν y * ap ν x) = X * ap ν x * ap ν y - X * ap ν y * ap ν x := by
      noncomm_ring
    rw [e1, ContinuousLinearMap.coe_sub, map_sub, tr_comm (ap ν x)]
    rw [e2, ContinuousLinearMap.coe_sub, map_sub] at h2
    exact h2
  exact (sub_eq_zero.1 hX0).symm

/-- **Existence of a Cartan involution**, in the form needed here. -/
theorem cartan {β : Bil E} (h : IsL β) (hn : (kil β).Nondegenerate) :
    ∃ γ, Eqv β γ ∧ ∀ g ∈ Aut γ, star g ∈ Aut γ := by
  obtain ⟨ν, hν, hst⟩ := min_star β
  have hνL : IsL ν := by
    refine closure_minimal ?_ isL_closed hν
    rintro γ ⟨g, g', h1, h2, -, h4⟩
    exact Eqv.isL ⟨g, g', h1, h2, h4⟩ h
  have hνn : (kil ν).Nondegenerate := by
    rw [nd_iff]
    have : disc ν = disc β :=
      closure_minimal (fun γ hγ => disc_orb hγ) (isClosed_eq disc_cont continuous_const) hν
    rw [this]; exact (nd_iff β).1 hn
  have hE : Eqv β ν := by
    obtain ⟨γ, hγ, g, g', h1, h2, -, h4⟩ := (mem_closure_iff_nhds.1 hν) _ (rigid hνL hνn)
    have h5 : Eqv β γ := ⟨g, g', h1, h2, h4⟩
    exact h5.trans (hγ (h5.isL h)).symm
  choose P hP using fun x => der_inner hνL hνn (hst _ (hνL.ad_der x))
  have hPP : ∀ x, P (P x) = x := fun x => ad_inj hνn (by rw [hP, hP, star_star])
  have hPb : ∀ x y, P (ap ν x y) = ap ν (P y) (P x) := fun x y => ad_inj hνn (by
    rw [hP, hνL.ad_br, hνL.ad_br, hP, hP, star_sub, star_mul, star_mul])
  let M : Fin (finrank ℝ E) → End E := fun j => (ap ν).flip (bb E j)
  let q : End E := ∑ j, star (M j) * M j
  have hq : ∀ x y, inner ℝ (q x) y = kil ν (P x) y := by
    intro x y
    rw [kil_apply, hP, LinearMap.trace_eq_sum_inner _ (bb E)]
    simp only [q, ContinuousLinearMap.sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    change inner ℝ (star (M j) (M j x)) y = inner ℝ (bb E j) (star (ap ν x) (ap ν y (bb E j)))
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hqs : star q = q := by simp [q, star_sum]
  have hqp : ∀ v, v ≠ 0 → 0 < inner ℝ (q v) v := by
    intro v hv
    have h1 : ap ν v ≠ 0 := fun h0 => hv (ad_inj hνn (by rw [h0, map_zero]))
    rw [hq, kil_apply, hP]; exact tr_star_pos h1
  obtain ⟨S, hS, hSq⟩ := exists_log q hqs hqp
  let L := exp ((1/2 : ℝ) • S)
  let L' := exp (-((1/2 : ℝ) • S))
  have l1 : L * L' = 1 := exp_mul_neg _
  have l2 : L' * L = 1 := exp_neg_mul _
  have l3 : L * L = q := by
    rw [← hSq, ← exp_add_comm' (Commute.refl _)]; congr 1; module
  have l4 : star L = L := by simp only [L, star_exp]; simp [hS]
  have l5 : star L' = L' := by simp only [L', star_exp]; simp [hS]
  have hv1 : ∀ v, L (L' v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, l1]; rfl
  have hv2 : ∀ v, L' (L v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, l2]; rfl
  let γ := exp (rho ((1/2 : ℝ) • S)) ν
  have hγ : ∀ x y, L (ap ν x y) = ap γ (L x) (L y) := fun x y => (exp_rho _ ν x y).symm
  have hLL : ∀ x y, L' (ap γ x y) = ap ν (L' x) (L' y) := fun x y => by
    have h1 := hγ (L' x) (L' y)
    rw [hv1, hv1] at h1; rw [← h1, hv2]
  refine ⟨γ, hE.trans ⟨L, L', l1, l2, hγ⟩, fun g hg => ?_⟩
  obtain ⟨⟨u, hu⟩, hg2⟩ := hg
  let g' : End E := (u⁻¹ : (End E)ˣ)
  have g1 : g * g' = 1 := by rw [← hu]; exact u.mul_inv
  have g2 : g' * g = 1 := by rw [← hu]; exact u.inv_mul
  have hg'A : g' ∈ Aut γ := Aut_inv ⟨⟨u, hu⟩, hg2⟩ g1 g2
  let a := L' * g * L
  let a' := L' * g' * L
  have a1 : a * a' = 1 := by
    calc a * a' = L' * g * (L * L') * g' * L := by simp only [a, a']; noncomm_ring
      _ = L' * (g * g') * L := by rw [l1]; noncomm_ring
      _ = 1 := by rw [g1, mul_one, l2]
  have a2 : a' * a = 1 := by
    calc a' * a = L' * g' * (L * L') * g * L := by simp only [a, a']; noncomm_ring
      _ = L' * (g' * g) * L := by rw [l1]; noncomm_ring
      _ = 1 := by rw [g2, mul_one, l2]
  have haA : ∀ x y, a (ap ν x y) = ap ν (a x) (a y) := fun x y => by
    simp only [a, ContinuousLinearMap.mul_apply, hγ, hg2, hLL]
  have haA' : ∀ x y, a' (ap ν x y) = ap ν (a' x) (a' y) := fun x y => by
    simp only [a', ContinuousLinearMap.mul_apply, hγ, hg'A.2, hLL]
  have hva : ∀ v, a (a' v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, a1]; rfl
  have key : ∀ x, q (P (a' (P x))) = star a (q x) := by
    intro x
    refine ext_inner_right ℝ fun y => ?_
    rw [hq, hPP, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, hq,
      kil_eqv a1 a2 haA, hva]
  have key2 : ∀ x, L' (star g (L x)) = P (a' (P x)) := by
    intro x
    have e1 : star a = L * star g * L' := by simp only [a, star_mul, l4, l5, mul_assoc]
    have e2 : ∀ v, q v = L (L v) := fun v => by rw [← l3]; rfl
    have h1 := key x
    rw [e1, e2, e2] at h1
    simp only [ContinuousLinearMap.mul_apply, hv2] at h1
    have h2 := congrArg L' (congrArg L' h1)
    rw [hv2, hv2, hv2] at h2
    exact h2.symm
  refine ⟨⟨star u, by rw [← hu]; rfl⟩, fun x y => ?_⟩
  have h6 : ∀ x y, L' (star g (L (ap ν x y))) = ap ν (L' (star g (L x))) (L' (star g (L y))) := fun x y => by
    rw [key2, key2, key2, hPb, haA', hPb]
  have h7 := congrArg L (h6 (L' x) (L' y))
  rw [hv1, hγ, hγ, hv1, hv1, hv1, hv1] at h7
  exact h7
end Pi2
end
end

/-! ### Part: Hlp -/
section
open Set Filter Topology unitInterval

noncomputable section
namespace Pi2

lemma Ho.lp_right {Y : Type*} [TopologicalSpace Y] {f g : C(I × I, Y)} (h : Ho f g) : Lp g := by
  obtain ⟨H⟩ := h
  obtain ⟨c, hc⟩ := H.prop 1
  exact ⟨c, fun z hz => by simpa using hc z hz⟩

lemma Ho.refl' {Y : Type*} [TopologicalSpace Y] {f : C(I × I, Y)} (h : Lp f) : Ho f f :=
  ContinuousMap.HomotopicWith.refl f h

/-- A continuous local section near `1` of a homomorphism. -/
structure Sec {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (p : G →* H) (sg : H → G) : Prop where
  one : sg 1 = 1
  ev : ∀ᶠ h in 𝓝 (1 : H), p (sg h) = h ∧ ContinuousAt sg h

/-- Homotopy lifting for homomorphisms with local sections. -/
theorem hlp {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (p : G →* H) {sg : H → G} (hsg : Sec p sg)
    (f : C(I × I, G)) (hf : Lp f) (φ g : C(I × I, H)) (hφ : ∀ z, φ z = p (f z)) (h : Ho φ g) :
    ∃ f₁ : C(I × I, G), Ho f f₁ ∧ ∀ z, p (f₁ z) = g z := by
  obtain ⟨Φ⟩ := h
  let Ψ : ℝ × (I × I) → H := fun q => Φ (projIcc 0 1 zero_le_one q.1, q.2)
  have hΨ : Continuous Ψ :=
    Φ.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)
  have hΨb : ∀ t, ∃ c, ∀ z ∈ bd, Ψ (t, z) = c := fun t => by
    obtain ⟨c, hc⟩ := Φ.prop (projIcc 0 1 zero_le_one t); exact ⟨c, hc⟩
  have hstep : ∀ T : ℝ, ∀ᶠ q : ℝ × ℝ in 𝓝 (T, T), ∀ z : I × I,
      p (sg (Ψ (q.2, z) * (Ψ (q.1, z))⁻¹)) = Ψ (q.2, z) * (Ψ (q.1, z))⁻¹ ∧
        ContinuousAt sg (Ψ (q.2, z) * (Ψ (q.1, z))⁻¹) := by
    intro T
    have h1 : ∀ z ∈ (univ : Set (I × I)), ∀ᶠ r : (ℝ × ℝ) × (I × I) in 𝓝 ((T, T), z),
        p (sg (Ψ (r.1.2, r.2) * (Ψ (r.1.1, r.2))⁻¹)) = Ψ (r.1.2, r.2) * (Ψ (r.1.1, r.2))⁻¹ ∧
        ContinuousAt sg (Ψ (r.1.2, r.2) * (Ψ (r.1.1, r.2))⁻¹) := by
      intro z _
      have hc : Continuous fun r : (ℝ × ℝ) × (I × I) => Ψ (r.1.2, r.2) * (Ψ (r.1.1, r.2))⁻¹ :=
        (hΨ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
          (hΨ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inv
      have h2 := hc.tendsto ((T, T), z)
      simp only [mul_inv_cancel] at h2
      exact h2 hsg.ev
    have h2 := IsCompact.eventually_forall_of_forall_eventually
      (P := fun (q : ℝ × ℝ) (z : I × I) => p (sg (Ψ (q.2, z) * (Ψ (q.1, z))⁻¹)) = Ψ (q.2, z) * (Ψ (q.1, z))⁻¹ ∧
        ContinuousAt sg (Ψ (q.2, z) * (Ψ (q.1, z))⁻¹)) isCompact_univ h1
    exact h2.mono fun q hq z => hq z (mem_univ z)
  let Q : ℝ → Prop := fun t => ∃ f₁ : C(I × I, G), Ho f f₁ ∧ ∀ z, p (f₁ z) = Ψ (t, z)
  have hQ : Q 1 := by
    refine icc_ind Q ⟨f, Ho.refl' hf, fun z => ?_⟩ (fun T hT => ?_)
    · simp only [Ψ, projIcc_left]
      rw [← hφ]; exact (Φ.map_zero_left z).symm
    · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hstep T)
      refine ⟨ε, hε, ?_⟩
      have key : ∀ t u : ℝ, |t - T| < ε → |u - T| < ε → Q t → Q u := by
        rintro t u ht hu ⟨f₁, h1, h2⟩
        let w : I → ℝ := fun r => t + r * (u - t)
        have hw : ∀ r, |w r - T| < ε := by
          intro r
          have h3 : w r - T = (1 - (r : ℝ)) * (t - T) + r * (u - T) := by simp only [w]; ring
          rw [abs_lt] at ht hu ⊢
          have h4 := r.2.1; have h5 := r.2.2
          rw [h3]
          constructor
          · rcases eq_or_lt_of_le h4 with h6 | h6
            · rw [← h6]; linarith
            · nlinarith
          · rcases eq_or_lt_of_le h4 with h6 | h6
            · rw [← h6]; linarith
            · nlinarith
        have hq : ∀ r z, _ := fun r z => hb (y := (t, w r)) (by
          rw [Prod.dist_eq]; exact max_lt (by simpa [Real.dist_eq] using ht) (by simpa [Real.dist_eq] using hw r)) z
        have hwc : Continuous w := by fun_prop
        let Θ : I × (I × I) → G := fun q => sg (Ψ (w q.1, q.2) * (Ψ (t, q.2))⁻¹) * f₁ q.2
        have hΘ : Continuous Θ := by
          refine Continuous.mul ?_ (f₁.continuous.comp continuous_snd)
          rw [continuous_iff_continuousAt]
          intro q
          have hc : Continuous fun q : I × (I × I) => Ψ (w q.1, q.2) * (Ψ (t, q.2))⁻¹ :=
            (hΨ.comp ((hwc.comp continuous_fst).prodMk continuous_snd)).mul
              (hΨ.comp (continuous_const.prodMk continuous_snd)).inv
          exact ContinuousAt.comp (f := fun q : I × (I × I) => Ψ (w q.1, q.2) * (Ψ (t, q.2))⁻¹)
            (hq q.1 q.2).2 hc.continuousAt
        have hp : ∀ r z, p (Θ (r, z)) = Ψ (w r, z) := by
          intro r z
          simp only [Θ, map_mul]; rw [(hq r z).1, h2, inv_mul_cancel_right]
        have hw0 : w 0 = t := by simp [w]
        have hw1 : w 1 = u := by simp [w]
        refine ⟨⟨fun z => Θ (1, z), hΘ.comp (continuous_const.prodMk continuous_id)⟩, h1.trans ?_, fun z => ?_⟩
        · refine Ho.mk Θ hΘ (fun z => ?_) (fun z => rfl) fun r => ?_
          · simp only [Θ, hw0, mul_inv_cancel, hsg.one, one_mul]
          · obtain ⟨c₁, hc₁⟩ := hΨb (w r)
            obtain ⟨c₂, hc₂⟩ := hΨb t
            obtain ⟨c₃, hc₃⟩ := h1.lp_right
            exact ⟨sg (c₁ * c₂⁻¹) * c₃, fun z hz => by simp only [Θ, hc₁ z hz, hc₂ z hz, hc₃ z hz]⟩
        · change p (Θ (1, z)) = _
          rw [hp, hw1]
      exact fun t _ u _ ht hu _ hQt => key t u ht hu hQt
  obtain ⟨f₁, h1, h2⟩ := hQ
  refine ⟨f₁, h1, fun z => ?_⟩
  rw [h2]
  simp only [Ψ, projIcc_right]
  exact Φ.map_one_left z

/-- Lifting of maps of the square along a homomorphism with local sections. -/
theorem sq_hlp {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] (p : G →* H) {sg : H → G} (hsg : Sec p sg)
    (f : C(I × I, H)) (h0 : f (0, 0) = 1) : ∃ g : C(I × I, G), ∀ z, p (g z) = f z := by
  let w : ℝ × (I × I) → I × I := fun q =>
    (projIcc 0 1 zero_le_one (q.1 * q.2.1), projIcc 0 1 zero_le_one (q.1 * q.2.2))
  have hw : Continuous w := by
    refine (continuous_projIcc.comp ?_).prodMk (continuous_projIcc.comp ?_) <;> fun_prop
  let Ψ : ℝ × (I × I) → H := fun q => f (w q)
  have hΨ : Continuous Ψ := f.continuous.comp hw
  have hstep : ∀ T : ℝ, ∀ᶠ q : ℝ × ℝ in 𝓝 (T, T), ∀ z : I × I,
      p (sg (Ψ (q.2, z) * (Ψ (q.1, z))⁻¹)) = Ψ (q.2, z) * (Ψ (q.1, z))⁻¹ ∧
        ContinuousAt sg (Ψ (q.2, z) * (Ψ (q.1, z))⁻¹) := by
    intro T
    have h1 : ∀ z ∈ (univ : Set (I × I)), ∀ᶠ r : (ℝ × ℝ) × (I × I) in 𝓝 ((T, T), z),
        p (sg (Ψ (r.1.2, r.2) * (Ψ (r.1.1, r.2))⁻¹)) = Ψ (r.1.2, r.2) * (Ψ (r.1.1, r.2))⁻¹ ∧
        ContinuousAt sg (Ψ (r.1.2, r.2) * (Ψ (r.1.1, r.2))⁻¹) := by
      intro z _
      have hc : Continuous fun r : (ℝ × ℝ) × (I × I) => Ψ (r.1.2, r.2) * (Ψ (r.1.1, r.2))⁻¹ :=
        (hΨ.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).mul
          (hΨ.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).inv
      have h2 := hc.tendsto ((T, T), z)
      simp only [mul_inv_cancel] at h2
      exact h2 hsg.ev
    have h2 := IsCompact.eventually_forall_of_forall_eventually
      (P := fun (q : ℝ × ℝ) (z : I × I) => p (sg (Ψ (q.2, z) * (Ψ (q.1, z))⁻¹)) = Ψ (q.2, z) * (Ψ (q.1, z))⁻¹ ∧
        ContinuousAt sg (Ψ (q.2, z) * (Ψ (q.1, z))⁻¹)) isCompact_univ h1
    exact h2.mono fun q hq z => hq z (mem_univ z)
  let Q : ℝ → Prop := fun t => ∃ g : C(I × I, G), ∀ z, p (g z) = Ψ (t, z)
  have hQ : Q 1 := by
    refine icc_ind Q ⟨.const _ 1, fun z => ?_⟩ (fun T hT => ?_)
    · have : w (0, z) = (0, 0) := by simp [w]
      simp only [Ψ, this, h0]; exact map_one p
    · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hstep T)
      refine ⟨ε, hε, ?_⟩
      rintro t _ u _ ht hu _ ⟨g, hg⟩
      have hq := hb (y := (t, u)) (by
        rw [Prod.dist_eq]; exact max_lt (by simpa [Real.dist_eq] using ht) (by simpa [Real.dist_eq] using hu))
      refine ⟨⟨fun z => sg (Ψ (u, z) * (Ψ (t, z))⁻¹) * g z, ?_⟩, fun z => ?_⟩
      · refine Continuous.mul ?_ g.continuous
        rw [continuous_iff_continuousAt]
        intro z
        have hc : Continuous fun z : I × I => Ψ (u, z) * (Ψ (t, z))⁻¹ :=
          (hΨ.comp (continuous_const.prodMk continuous_id)).mul
            (hΨ.comp (continuous_const.prodMk continuous_id)).inv
        exact ContinuousAt.comp (f := fun z : I × I => Ψ (u, z) * (Ψ (t, z))⁻¹) (hq z).2 hc.continuousAt
      · change p (sg (Ψ (u, z) * (Ψ (t, z))⁻¹) * g z) = _
        rw [map_mul, (hq z).1, hg, inv_mul_cancel_right]
  obtain ⟨g, hg⟩ := hQ
  refine ⟨g, fun z => ?_⟩
  rw [hg]
  have : w (1, z) = z := by simp [w]
  simp only [Ψ, this]

/-- Free homotopies become based after dividing by the boundary value. -/
lemma ho_rel {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {f f₁ : C(I × I, G)}
    (h : Ho f f₁) (hf : ∀ z ∈ bd, f z = 1) : ∃ H : C(I × (I × I), G), (∀ z, H (0, z) = f z) ∧
      (∀ z, H (1, z) = (f₁ (0, 0))⁻¹ * f₁ z) ∧ ∀ t, ∀ z ∈ bd, H (t, z) = 1 := by
  obtain ⟨Φ⟩ := h
  have h0 : ((0, 0) : I × I) ∈ bd := Or.inl rfl
  refine ⟨⟨fun q => (Φ (q.1, (0, 0)))⁻¹ * Φ q, ?_⟩, fun z => ?_, fun z => ?_, fun t z hz => ?_⟩
  · exact (Φ.continuous.comp (continuous_fst.prodMk continuous_const)).inv.mul Φ.continuous
  · change (Φ (0, (0, 0)))⁻¹ * Φ (0, z) = _
    have h1 : ∀ z, Φ (0, z) = f z := Φ.map_zero_left
    rw [h1, h1, hf _ h0]; simp
  · change (Φ (1, (0, 0)))⁻¹ * Φ (1, z) = _
    have h1 : ∀ z, Φ (1, z) = f₁ z := Φ.map_one_left
    rw [h1, h1]
  · obtain ⟨c, hc⟩ := Φ.prop t
    have h1 : ∀ z ∈ bd, Φ (t, z) = c := hc
    change (Φ (t, (0, 0)))⁻¹ * Φ (t, z) = 1
    rw [h1 _ h0, h1 z hz, inv_mul_cancel]

/-- All squares with boundary at `1` are null-homotopic. -/
def Null (G : Type*) [Monoid G] [TopologicalSpace G] : Prop :=
  ∀ f : C(I × I, G), (∀ z ∈ bd, f z = 1) → Ho f (.const _ 1)

lemma ho_norm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {f f₁ : C(I × I, G)}
    (h : Ho f f₁) (hf : ∀ z ∈ bd, f z = 1) :
    ∃ f₂ : C(I × I, G), Ho f f₂ ∧ (∀ z, f₂ z = (f₁ (0, 0))⁻¹ * f₁ z) ∧ ∀ z ∈ bd, f₂ z = 1 := by
  obtain ⟨H, h0, h1, hb⟩ := ho_rel h hf
  refine ⟨⟨fun z => H (1, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    Ho.mk H H.continuous h0 (fun z => rfl) fun t => ⟨1, hb t⟩, h1, hb 1⟩

lemma ho_const {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {f f₁ : C(I × I, G)}
    (h : Ho f f₁) (hf : ∀ z ∈ bd, f z = 1) (hc : ∀ z, f₁ z = f₁ (0, 0)) : Ho f (.const _ 1) := by
  obtain ⟨f₂, h1, h2, -⟩ := ho_norm h hf
  have : f₂ = .const _ 1 := ContinuousMap.ext fun z => by rw [h2, hc z]; simp
  rwa [this] at h1
end Pi2
end
end

/-! ### Part: Lie1 -/
section
open Set Filter Topology

noncomputable section
namespace Pi2
open HSFormal.GY

/-- Groups without small subgroups carry an exponential chart. -/
theorem nss_exp {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] (h : HSFormal.NoSmallSubgroups G) :
    ∃ d : ℕ, Nonempty (LocalExpStructure G (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨w⟩ := HSFormal.GY.nonempty_weakGleasonNorm h
  obtain ⟨g⟩ := w.nonempty_gleasonNorm
  exact g.exists_localExpStructure

variable {G : Type*} [Group G] [TopologicalSpace G] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma exp_ext (S : LocalExpStructure G E) {X Y : E} (h : ∀ t : ℝ, S.exp (t • X) = S.exp (t • Y)) :
    X = Y := by
  have hX : ∀ Z : E, ∀ᶠ t : ℝ in 𝓝 0, t • Z ∈ S.chart.source := fun Z => by
    have h1 : Tendsto (fun t : ℝ => t • Z) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t • Z := by fun_prop
      simpa using this.tendsto 0
    exact h1 S.source_mem_nhds
  have h2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t • X ∈ S.chart.source ∧ t • Y ∈ S.chart.source :=
    nhdsWithin_le_nhds ((hX X).and (hX Y))
  obtain ⟨t, ht, ht0⟩ := (h2.and self_mem_nhdsWithin).exists
  exact smul_right_injective E ht0 (S.injOn_exp ht.1 ht.2 (h t))

/-- Every one-parameter subgroup is `t ↦ exp (t X)`. -/
lemma one_param [T2Space G] (S : LocalExpStructure G E) (γ : ℝ → G) (hc : Continuous γ)
    (ha : ∀ s t, γ (s + t) = γ s * γ t) : ∃ X : E, ∀ t, γ t = S.exp (t • X) := by
  have h0 : γ 0 = 1 := by
    have := ha 0 0; rw [add_zero] at this; exact mul_eq_left.1 this.symm
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 S.source_mem_nhds
  have hlog : Tendsto (fun t => S.chart.symm (γ t)) (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt S.chart.symm (γ 0) := by
      rw [h0]; exact S.chart.continuousAt_symm S.one_mem_target
    have h2 := ContinuousAt.comp (f := γ) h1 hc.continuousAt
    have h3 : S.chart.symm (γ 0) = 0 := by
      rw [h0]; have := S.symm_exp S.zero_mem_source; rwa [S.exp_zero] at this
    have h4 : Tendsto (fun t => S.chart.symm (γ t)) (𝓝 0) (𝓝 (S.chart.symm (γ 0))) := h2
    rwa [h3] at h4
  have h1 : ∀ᶠ t in 𝓝 (0:ℝ), ‖S.chart.symm (γ t)‖ < r / 2 ∧ γ t ∈ S.chart.target := by
    refine Filter.Eventually.and ?_ ?_
    · have := hlog.norm; rw [norm_zero] at this; exact this (gt_mem_nhds (by positivity))
    · have := hc.tendsto 0; rw [h0] at this; exact this S.target_mem_nhds
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
  let e := ε / 2
  have he : 0 < e := by positivity
  have hb' : ∀ t : ℝ, |t| ≤ e → ‖S.chart.symm (γ t)‖ < r / 2 ∧ S.exp (S.chart.symm (γ t)) = γ t := fun t ht => by
    have h2 := hb (y := t) (by rw [Real.dist_eq, sub_zero]; exact ht.trans_lt (half_lt_self hε))
    exact ⟨h2.1, S.exp_symm h2.2⟩
  let Y := S.chart.symm (γ e)
  have hhalf : ∀ n : ℕ, S.chart.symm (γ (e / 2 ^ n)) = ((2:ℝ) ^ n)⁻¹ • Y := by
    intro n
    induction n with
    | zero => simp [Y]
    | succ n ih =>
      have hp : ∀ m : ℕ, |e / 2 ^ m| ≤ e := fun m => by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_self he.le (one_le_pow₀ (by norm_num))
      have a1 := hb' _ (hp n)
      have a2 := hb' _ (hp (n+1))
      set Z := S.chart.symm (γ (e / 2 ^ (n+1))) with hZ
      have a3 : S.exp ((2:ℝ) • Z) = S.exp (S.chart.symm (γ (e / 2 ^ n))) := by
        rw [a1.2]
        have : (2:ℝ) • Z = ((1:ℝ) + 1) • Z := by norm_num
        rw [this, S.exp_add_smul, one_smul, a2.2, ← ha]; congr 1; rw [pow_succ]; ring
      have a4 : (2:ℝ) • Z = S.chart.symm (γ (e / 2 ^ n)) := by
        refine S.injOn_exp (hrs ?_) (hrs ?_) a3
        · rw [mem_ball_zero_iff, norm_smul]; norm_num; linarith [a2.1]
        · rw [mem_ball_zero_iff]; linarith [a1.1]
      rw [ih] at a4
      have : Z = (2:ℝ)⁻¹ • ((2:ℝ) • Z) := by rw [smul_smul]; norm_num
      rw [this, a4, smul_smul, pow_succ]; congr 1; field_simp
  have hN : ∀ (x : G) (m : ℕ) (t : ℝ), γ (m * t) = γ t ^ m := fun _ m t => by
    induction m with
    | zero => simp [h0]
    | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, ha, ih, pow_succ]
  have hdy : ∀ n m : ℕ, γ (m * (e / 2 ^ n)) = S.exp ((m * (e / 2 ^ n)) • (e⁻¹ • Y)) := by
    intro n m
    have hp : |e / 2 ^ n| ≤ e := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_self he.le (one_le_pow₀ (by norm_num))
    rw [hN 1, ← (hb' _ hp).2, hhalf, ← S.exp_natCast_smul, smul_smul, smul_smul]
    congr 2; field_simp
  refine ⟨e⁻¹ • Y, ?_⟩
  have hc2 : Continuous fun t : ℝ => S.exp (t • (e⁻¹ • Y)) := S.continuous_exp.comp (by fun_prop)
  have hpos : ∀ t : ℝ, 0 ≤ t → γ t = S.exp (t • (e⁻¹ • Y)) := by
    intro t ht
    have hlim : Tendsto (fun n : ℕ => (⌊t / (e / 2 ^ n)⌋₊ : ℝ) * (e / 2 ^ n)) atTop (𝓝 t) := by
      have h2 : Tendsto (fun n : ℕ => e / 2 ^ n) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).const_mul e
        simpa [div_eq_mul_inv] using this
      have h3 : Tendsto (fun n : ℕ => t - e / 2 ^ n) atTop (𝓝 t) := by simpa using h2.const_sub t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds (fun n => ?_) (fun n => ?_)
      · have hq : 0 < e / 2 ^ n := by positivity
        have := (Nat.lt_floor_add_one (t / (e / 2 ^ n))).le
        rw [div_le_iff₀ hq] at this
        change t - e / 2 ^ n ≤ _; linarith
      · have hq : 0 < e / 2 ^ n := by positivity
        have := Nat.floor_le (div_nonneg ht hq.le)
        rwa [le_div_iff₀ hq] at this
    exact tendsto_nhds_unique ((hc.tendsto t).comp hlim)
      (((hc2.tendsto t).comp hlim).congr fun n => (hdy n _).symm)
  intro t
  rcases le_total 0 t with ht | ht
  · exact hpos t ht
  · have h2 := hpos (-t) (by linarith)
    have h3 : γ t * γ (-t) = 1 := by rw [← ha]; simp [h0]
    rw [h2, neg_smul, S.exp_neg] at h3
    exact mul_inv_eq_one.1 h3

/-- The differential of a homomorphism. -/
lemma dhom {H : Type*} [Group H] [TopologicalSpace H] [T2Space H] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (S : LocalExpStructure G E) (T : LocalExpStructure H F) (p : G →* H) (hp : Continuous p) :
    ∃ D : E →L[ℝ] F, ∀ X, p (S.exp X) = T.exp (D X) := by
  have h1 : ∀ X, ∃ Y : F, ∀ t : ℝ, p (S.exp (t • X)) = T.exp (t • Y) := fun X =>
    one_param T (fun t => p (S.exp (t • X))) (hp.comp (S.continuous_exp.comp (by fun_prop)))
      fun s t => by rw [S.exp_add_smul, map_mul]
  choose D hD using h1
  have hs : ∀ (c : ℝ) X, D (c • X) = c • D X := fun c X => exp_ext T fun t => by
    rw [← hD, smul_smul, hD, smul_smul]
  have hD1 : ∀ X, p (S.exp X) = T.exp (D X) := fun X => by simpa using hD X 1
  have ha : ∀ X Y, D (X + Y) = D X + D Y := fun X Y => exp_ext T fun t => by
    rw [← hD, smul_add, smul_add]
    have h2 := (hp.tendsto _).comp (S.trotter (t • X) (t • Y))
    have h3 := T.trotter (t • D X) (t • D Y)
    refine tendsto_nhds_unique h2 (h3.congr fun n => ?_)
    simp only [Function.comp, map_pow, map_mul, hD1, hs]
  exact ⟨LinearMap.toContinuousLinearMap ⟨⟨D, ha⟩, hs⟩, hD1⟩
end Pi2
end
end

/-! ### Part: Semi -/
section
open Set Filter Topology unitInterval

noncomputable section
namespace Pi2
open HSFormal.GY

section abel
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma symm_one' (S : LocalExpStructure G E) : S.chart.symm 1 = 0 := by
  have := S.symm_exp S.zero_mem_source; rwa [S.exp_zero] at this

lemma exp_add_ab (S : LocalExpStructure G E) (hc : ∀ x y : G, x * y = y * x) (X Y : E) :
    S.exp (X + Y) = S.exp X * S.exp Y := by
  refine tendsto_nhds_unique (S.trotter X Y) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : Commute (S.exp ((n : ℝ)⁻¹ • X)) (S.exp ((n : ℝ)⁻¹ • Y)) := hc _ _
  rw [h1.mul_pow, ← S.exp_natCast_smul, ← S.exp_natCast_smul, smul_smul, smul_smul, mul_inv_cancel₀ hn0,
    one_smul, one_smul]

/-- **Abelian case.** -/
theorem abel_null (S : LocalExpStructure G E) (hc : ∀ x y : G, x * y = y * x) : Null G := by
  intro f hf
  let p : Multiplicative E →* G :=
    { toFun := fun X => S.exp X.toAdd
      map_one' := S.exp_zero
      map_mul' := fun X Y => exp_add_ab S hc _ _ }
  have hsec : Sec p fun h => Multiplicative.ofAdd (S.chart.symm h) := by
    refine ⟨by rw [symm_one' S]; rfl, ?_⟩
    filter_upwards [S.target_mem_nhds] with h hh
    exact ⟨S.exp_symm hh, continuous_ofAdd.continuousAt.comp (S.chart.continuousAt_symm hh)⟩
  obtain ⟨g₀, hg₀⟩ := sq_hlp p hsec f (hf _ (Or.inl rfl))
  let g : I × I → E := fun z => (g₀ z).toAdd
  have hgc : Continuous g := continuous_toAdd.comp g₀.continuous
  have hg : ∀ z, S.exp (g z) = f z := hg₀
  have hlc : ∀ q : I → I × I, Continuous q → (∀ t, q t ∈ bd) → ∀ s t, g (q s) = g (q t) := by
    intro q hq hqb
    have h1 : IsLocallyConstant fun t => g (q t) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro s
      have h2 : Tendsto (fun t => g (q t) - g (q s)) (𝓝 s) (𝓝 0) := by
        have : Continuous fun t => g (q t) - g (q s) := (hgc.comp hq).sub continuous_const
        simpa using this.tendsto s
      filter_upwards [h2 S.source_mem_nhds] with t ht
      have h3 : S.exp (g (q t) - g (q s)) = S.exp 0 := by
        rw [sub_eq_add_neg, exp_add_ab S hc, S.exp_neg, hg, hg, hf _ (hqb t), hf _ (hqb s), S.exp_zero]; simp
      exact sub_eq_zero.1 (S.injOn_exp ht S.zero_mem_source h3)
    exact fun s t => h1.apply_eq_of_preconnectedSpace s t
  have hb : ∀ z ∈ bd, g z = g (0, 0) := by
    have a1 : ∀ y, g (0, y) = g (0, 0) := fun y =>
      hlc (fun t => (0, t)) (by fun_prop) (fun t => Or.inl rfl) y 0
    have a2 : ∀ x, g (x, 0) = g (0, 0) := fun x =>
      hlc (fun t => (t, 0)) (by fun_prop) (fun t => Or.inr (Or.inr (Or.inl rfl))) x 0
    rintro ⟨x, y⟩ hz
    rcases hz with h | h | h | h
    · change x = 0 at h; rw [h, a1]
    · change x = 1 at h; rw [h, ← a2 1]
      exact hlc (fun t => (1, t)) (by fun_prop) (fun t => Or.inr (Or.inl rfl)) y 0
    · change y = 0 at h; rw [h, a2]
    · change y = 1 at h; rw [h, ← a1 1]
      exact hlc (fun t => (t, 1)) (by fun_prop) (fun t => Or.inr (Or.inr (Or.inr rfl))) x 0
  refine Ho.mk (fun q => S.exp ((1 - (q.1 : ℝ)) • g q.2)) ?_ (fun z => by simp [hg]) (fun z => by simp)
    fun t => ⟨S.exp ((1 - (t : ℝ)) • g (0, 0)), fun z hz => by simp only [hb z hz]⟩
  have c1 : Continuous fun q : I × (I × I) => (1 - (q.1 : ℝ)) := by fun_prop
  exact S.continuous_exp.comp (c1.smul (hgc.comp continuous_snd))
end abel

section semi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]

lemma Aut_unit {β : Bil E} (a : Aut β) : Ring.inverse (a : End E) ∈ Aut β :=
  Aut_inv a.2 (Ring.mul_inverse_cancel _ a.2.1) (Ring.inverse_mul_cancel _ a.2.1)

instance autGroup (β : Bil E) : Group (Aut β) :=
  { (inferInstance : Monoid (Aut β)) with
    inv := fun a => ⟨Ring.inverse (a : End E), Aut_unit a⟩
    inv_mul_cancel := fun a => Subtype.ext (Ring.inverse_mul_cancel _ a.2.1) }

instance autTop (β : Bil E) : IsTopologicalGroup (Aut β) where
  continuous_mul := continuous_mul (M := Aut β)
  continuous_inv := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro a
    obtain ⟨u, hu⟩ := a.2.1
    have h1 : ContinuousAt Ring.inverse (a : End E) := by
      rw [← hu]; exact NormedRing.inverse_continuousAt u
    exact ContinuousAt.comp (f := fun a : Aut β => (a : End E)) h1 continuous_subtype_val.continuousAt

/-- Squares of automorphisms of a semisimple Lie product are null-homotopic. -/
theorem aut_null' {β : Bil E} (h : IsL β) (hn : (kil β).Nondegenerate) : Null (Aut β) := by
  obtain ⟨γ, ⟨g, g', h1, h2, h3⟩, hst⟩ := cartan h hn
  have h4 : ∀ v, g (g' v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, h1]; rfl
  have h5 : ∀ v, g' (g v) = v := fun v => by rw [← ContinuousLinearMap.mul_apply, h2]; rfl
  have h6 : ∀ x y, g' (ap γ x y) = ap β (g' x) (g' y) := fun x y => by
    have := h3 (g' x) (g' y); rw [h4, h4] at this; rw [← this, h5]
  have hu : IsUnit g := ⟨⟨g, g', h1, h2⟩, rfl⟩
  have hu' : IsUnit g' := ⟨⟨g', g, h2, h1⟩, rfl⟩
  let φ : C(Aut β, Aut γ) := ⟨fun a => ⟨g * a * g', (hu.mul a.2.1).mul hu', fun x y => by
    simp only [ContinuousLinearMap.mul_apply, h6, a.2.2, h3]⟩,
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _⟩
  let ψ : C(Aut γ, Aut β) := ⟨fun a => ⟨g' * a * g, (hu'.mul a.2.1).mul hu, fun x y => by
    simp only [ContinuousLinearMap.mul_apply, h6, a.2.2, h3]⟩,
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _⟩
  have hψφ : ∀ a, ψ (φ a) = a := fun a => Subtype.ext (by
    change g' * (g * a * g') * g = a
    calc _ = (g' * g) * a * (g' * g) := by noncomm_ring
      _ = _ := by rw [h2, one_mul, mul_one])
  have hφ1 : φ 1 = 1 := Subtype.ext (by change g * 1 * g' = 1; rw [mul_one, h1])
  have hψ1 : ψ 1 = 1 := by rw [← hφ1, hψφ]
  intro f hf
  have h7 := (aut_null γ hst (φ.comp f) fun z hz => by
    change φ (f z) = 1; rw [hf z hz, hφ1]).map ψ
  have e1 : ψ.comp (φ.comp f) = f := ContinuousMap.ext fun z => hψφ _
  have e2 : ψ.comp (ContinuousMap.const (I × I) (1 : Aut γ)) = ContinuousMap.const (I × I) (1 : Aut β) :=
    ContinuousMap.ext fun z => hψ1
  rw [e1, e2] at h7; exact h7

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- The Lie product of a group with an exponential chart. -/
def brk (S : LocalExpStructure G E) : Bil E := mkB S.ad

@[simp] lemma ap_brk (S : LocalExpStructure G E) : ap (brk S) = S.ad := rfl

lemma Ad_mem (S : LocalExpStructure G E) (g : G) : (S.Ad g : End E) ∈ Aut (brk S) := by
  refine ⟨(S.Ad g).isUnit, fun X Y => ?_⟩
  have h1 : S.ad ((S.Ad g : End E) X) = (S.Ad g : End E) * S.ad X * ((S.Ad g)⁻¹ : (End E)ˣ) := by
    refine S.ad_eq fun t => ?_
    let _ : NormedAlgebra ℚ (End E) := NormedAlgebra.restrictScalars ℚ ℝ (End E)
    have e1 : S.exp (t • (S.Ad g : End E) X) = g * S.exp (t • X) * g⁻¹ := by
      rw [S.Ad_spec, map_smul]
    have e2 : t • ((S.Ad g : End E) * S.ad X * ((S.Ad g)⁻¹ : (End E)ˣ)) =
        (S.Ad g : End E) * (t • S.ad X) * ((S.Ad g)⁻¹ : (End E)ˣ) := by
      rw [mul_smul_comm, smul_mul_assoc]
    rw [e1, e2, NormedSpace.exp_units_conj, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, S.Ad_exp_smul]
  rw [ap_brk, h1]
  simp only [ContinuousLinearMap.mul_apply]
  have e3 : ∀ v, (((S.Ad g)⁻¹ : (End E)ˣ) : End E) ((S.Ad g : End E) v) = v := fun v => by
    rw [← ContinuousLinearMap.mul_apply, Units.inv_mul]; rfl
  rw [e3]

lemma brk_L (S : LocalExpStructure G E) : IsL (brk S) where
  alt := fun X => by
    obtain ⟨δ, hδ, h⟩ := fix_small (W := E)
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ‖t • S.ad X‖ < δ := by
      have : Continuous fun t : ℝ => ‖t • S.ad X‖ := by fun_prop
      have h2 := this.tendsto 0
      simp only [zero_smul, norm_zero] at h2
      exact h2 (gt_mem_nhds hδ)
    have h1' : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t • S.ad X‖ < δ := nhdsWithin_le_nhds h1
    obtain ⟨t, ht, ht0⟩ := (h1'.and self_mem_nhdsWithin).exists
    have h3 : NormedSpace.exp (t • S.ad X) X = X := by
      rw [← S.Ad_exp_smul]
      refine exp_ext S fun s => ?_
      rw [← map_smul, ← S.Ad_spec, (S.commute_exp_smul X t s).eq, mul_inv_cancel_right]
    have h4 := h _ ht X h3
    rw [ContinuousLinearMap.smul_apply] at h4
    exact (smul_eq_zero.1 h4).resolve_left ht0
  jac := fun X => by
    obtain ⟨δ, hδ, h⟩ := der_small (brk S)
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ‖t • S.ad X‖ < δ := by
      have : Continuous fun t : ℝ => ‖t • S.ad X‖ := by fun_prop
      have h2 := this.tendsto 0
      simp only [zero_smul, norm_zero] at h2
      exact h2 (gt_mem_nhds hδ)
    have h1' : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t • S.ad X‖ < δ := nhdsWithin_le_nhds h1
    obtain ⟨t, ht, ht0⟩ := (h1'.and self_mem_nhdsWithin).exists
    have h3 := h _ ht (by rw [← S.Ad_exp_smul]; exact Ad_mem S _)
    intro Y Z
    have h4 := der_iff.1 h3 Y Z
    simp only [ContinuousLinearMap.smul_apply, map_smul, ← smul_add] at h4
    exact smul_right_injective E ht0 h4

/-- **Semisimple case.** -/
theorem semi_null (S : LocalExpStructure G E) (hn : (kil (brk S)).Nondegenerate) : Null G := by
  intro f hf
  let p : G →* Aut (brk S) :=
    { toFun := fun g => ⟨S.Ad g, Ad_mem S g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  have hpc : Continuous p := Continuous.subtype_mk S.continuous_Ad _
  have hinj : Function.Injective S.ad := fun x y h => ad_inj hn h
  obtain ⟨P, hP⟩ : ∃ P : End E →L[ℝ] E, ∀ x, P (S.ad x) = x := by
    obtain ⟨g, hg⟩ := (S.ad : E →ₗ[ℝ] End E).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hinj)
    exact ⟨LinearMap.toContinuousLinearMap g, fun x => LinearMap.congr_fun hg x⟩
  have h0 : HasStrictFDerivAt (NormedSpace.exp : End E → End E) ((ContinuousLinearEquiv.refl ℝ (End E) :
      End E ≃L[ℝ] End E) : End E →L[ℝ] End E) 0 := hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := End E)
  let T := h0.toOpenPartialHomeomorph (NormedSpace.exp : End E → End E)
  have hT0 : (0 : End E) ∈ T.source := h0.mem_toOpenPartialHomeomorph_source
  have hT : ∀ x, T x = NormedSpace.exp x := fun x => rfl
  have hT1 : (1 : End E) ∈ T.target := by
    have := T.map_source hT0; rwa [hT, NormedSpace.exp_zero] at this
  have hTs : T.symm 1 = 0 := by
    have := T.left_inv hT0; rwa [hT, NormedSpace.exp_zero] at this
  obtain ⟨δ, hδ, hder⟩ := der_small (brk S)
  have hsec : Sec p fun m => S.exp (P (T.symm (m : End E))) := by
    refine ⟨by simp [hTs], ?_⟩
    have hc : Tendsto (fun m : Aut (brk S) => (m : End E)) (𝓝 1) (𝓝 1) :=
      continuous_subtype_val.tendsto (1 : Aut (brk S))
    have h1 : ∀ᶠ m : Aut (brk S) in 𝓝 1, (m : End E) ∈ T.target := hc (T.open_target.mem_nhds hT1)
    have h2 : ∀ᶠ m : Aut (brk S) in 𝓝 1, ‖T.symm (m : End E)‖ < δ := by
      have h3 := ((T.continuousAt_symm hT1).tendsto.comp hc).norm
      rw [hTs, norm_zero] at h3
      exact h3 (gt_mem_nhds hδ)
    filter_upwards [h1, h2] with m hm1 hm2
    have hm3 : NormedSpace.exp (T.symm (m : End E)) = m := T.right_inv hm1
    constructor
    · apply Subtype.ext
      obtain ⟨d, hd⟩ := der_inner (brk_L S) hn (hder _ hm2 (by rw [hm3]; exact m.2))
      have hd' : S.ad d = T.symm (m : End E) := hd
      change (S.Ad (S.exp (P (T.symm (m : End E)))) : End E) = m
      rw [← hd', hP, S.Ad_exp, hd', hm3]
    · have c1 : ContinuousAt (fun m : Aut (brk S) => T.symm (m : End E)) m :=
        ContinuousAt.comp (f := fun m : Aut (brk S) => (m : End E)) (T.continuousAt_symm hm1)
          continuous_subtype_val.continuousAt
      exact ContinuousAt.comp (f := fun m : Aut (brk S) => T.symm (m : End E))
        (g := fun x => S.exp (P x)) (S.continuous_exp.comp P.continuous).continuousAt c1
  let φ : C(I × I, Aut (brk S)) := ⟨fun z => p (f z), hpc.comp f.continuous⟩
  obtain ⟨f₁, h1, h2⟩ := hlp p hsec f ⟨1, hf⟩ φ _ (fun z => rfl)
    (aut_null' (brk_L S) hn φ fun z hz => by change p (f z) = 1; rw [hf z hz, map_one])
  refine ho_const h1 hf fun z => ?_
  have hker : ∀ᶠ g in 𝓝 (1 : G), p g = 1 → g = 1 := by
    obtain ⟨ε, hε, hfix⟩ := fix_small (W := E)
    have a1 : ∀ᶠ g in 𝓝 (1 : G), ‖S.ad (S.chart.symm g)‖ < ε := by
      have h3 := ((S.ad.continuous.tendsto _).comp (S.chart.continuousAt_symm S.one_mem_target).tendsto).norm
      rw [symm_one' S, map_zero, norm_zero] at h3
      exact h3 (gt_mem_nhds hε)
    filter_upwards [a1, S.target_mem_nhds] with g hg1 hg2 hg3
    have a2 : NormedSpace.exp (S.ad (S.chart.symm g)) = 1 := by
      rw [← S.Ad_exp, S.exp_symm hg2]; exact congrArg Subtype.val hg3
    have a3 : S.ad (S.chart.symm g) = 0 := ContinuousLinearMap.ext fun v =>
      hfix _ hg1 v (by rw [a2]; rfl)
    have a4 : S.chart.symm g = 0 := hinj (by rw [a3, map_zero])
    rw [← S.exp_symm hg2, a4, S.exp_zero]
  have hlc : IsLocallyConstant f₁ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s
    have a1 : Tendsto (fun t => f₁ t * (f₁ s)⁻¹) (𝓝 s) (𝓝 1) := by
      have : Continuous fun t => f₁ t * (f₁ s)⁻¹ := f₁.continuous.mul continuous_const
      simpa using this.tendsto s
    filter_upwards [a1 hker] with t ht
    have a2 := ht (by rw [map_mul, map_inv, h2, h2]; simp)
    exact mul_inv_eq_one.1 a2
  exact hlc.apply_eq_of_preconnectedSpace z (0, 0)
end semi
end Pi2
end
end

/-! ### Part: Step -/
section
open Set Filter Topology unitInterval Module

noncomputable section
namespace Pi2
open HSFormal.GY HSFormal

/-- The model space. -/
abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)

lemma nss_inj {A B : Type*} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (φ : A →* B) (hc : Continuous φ) (hi : Function.Injective φ) (h : NoSmallSubgroups B) :
    NoSmallSubgroups A := by
  obtain ⟨W, hW, hs⟩ := h
  refine ⟨φ ⁻¹' W, hc.continuousAt.preimage_mem_nhds (by rwa [map_one]), fun P hP => ?_⟩
  have h1 : P.map φ = ⊥ := hs _ (by rintro _ ⟨x, hx, rfl⟩; exact hP hx)
  rw [Subgroup.map_eq_bot_iff, (MonoidHom.ker_eq_bot_iff φ).2 hi] at h1
  exact le_bot_iff.1 h1

lemma nss_rep {A R : Type*} [Group A] [TopologicalSpace A] [NormedRing R] [NormedAlgebra ℝ R]
    (φ : A →* R) (hc : Continuous φ) (hi : ∀ x, φ x = 1 → x = 1) : NoSmallSubgroups A := by
  refine ⟨φ ⁻¹' Metric.ball 1 (1/2), hc.continuousAt.preimage_mem_nhds (by
    rw [map_one]; exact Metric.ball_mem_nhds _ (by norm_num)), fun P hP => ?_⟩
  rw [eq_bot_iff]
  intro x hx
  have hb : ∀ n : ℕ, ‖φ (x ^ (2 ^ n)) - 1‖ ≤ 1/2 := fun n => by
    have := hP (P.pow_mem hx (2 ^ n))
    exact (mem_ball_iff_norm.1 this).le
  have hg : ∀ n : ℕ, (3/2 : ℝ) ^ n * ‖φ x - 1‖ ≤ ‖φ (x ^ (2 ^ n)) - 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      set a := φ (x ^ (2 ^ n)) - 1 with ha
      have h1 : φ (x ^ (2 ^ (n+1))) - 1 = (2:ℝ) • a + a * a := by
        rw [pow_succ, pow_mul, pow_two, map_mul, ha, two_smul]; noncomm_ring
      have h2 : ‖(2:ℝ) • a‖ ≤ ‖(2:ℝ) • a + a * a‖ + ‖a * a‖ := by
        have := norm_sub_le ((2:ℝ) • a + a * a) (a * a); rwa [add_sub_cancel_right] at this
      have h3 : ‖a * a‖ ≤ ‖a‖ * ‖a‖ := norm_mul_le _ _
      have h5 := hb n
      rw [norm_smul, Real.norm_ofNat] at h2
      rw [h1, pow_succ]
      nlinarith [norm_nonneg a]
  have h0 : ‖φ x - 1‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖φ x - 1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ‖φ x - 1‖) (by norm_num : (1:ℝ) < 3/2)
    rw [div_lt_iff₀ hpos] at hn
    linarith [hg n, hb n]
  exact (Subgroup.mem_bot).2 (hi x (sub_eq_zero.1 (norm_eq_zero.1 h0)))

/-- Groups of smaller dimension. -/
def IH (d : ℕ) : Prop := ∀ d' < d, ∀ (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [T2Space L] [LocallyCompactSpace L] [ConnectedSpace L], NoSmallSubgroups L →
  Nonempty (LocalExpStructure L (ES d')) → Null L

/-- **Induction step**: a representation with nontrivial, non-discrete kernel. -/
theorem step {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    [LocallyCompactSpace L] [ConnectedSpace L] {d : ℕ} (S : LocalExpStructure L (ES d))
    (hN : NoSmallSubgroups L) (ih : IH d) {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (p : L →* R) (hp : Continuous p) {X₀ : ES d} (hX₀ : X₀ ≠ 0) (h0 : ∀ t : ℝ, p (S.exp (t • X₀)) = 1)
    (hne : ∃ g, p g ≠ 1) : Null L := by
  let C : Subgroup L := p.ker
  have hCc : IsClosed (C : Set L) := by
    have : (C : Set L) = p ⁻¹' {1} := by ext x; exact MonoidHom.mem_ker
    rw [this]; exact isClosed_singleton.preimage hp
  -- the quotient
  let q : L ⧸ C →* R := QuotientGroup.lift C p le_rfl
  have hqc : Continuous q := by
    refine (QuotientGroup.isQuotientMap_mk C).continuous_iff.2 ?_
    exact hp
  have hqi : ∀ x, q x = 1 → x = 1 := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    intro h
    exact (QuotientGroup.eq_one_iff g).2 h
  have hQN : NoSmallSubgroups (L ⧸ C) := nss_rep q hqc hqi
  have : T1Space (L ⧸ C) := QuotientGroup.t1Space_iff.mpr hCc
  have hQT : T2Space (L ⧸ C) := IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
  have hQL : LocallyCompactSpace (L ⧸ C) := QuotientGroup.isOpenQuotientMap_mk.locallyCompactSpace
  have hQC : ConnectedSpace (L ⧸ C) :=
    QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk
  obtain ⟨d', ⟨S'⟩⟩ := nss_exp hQN
  let π : L →* L ⧸ C := QuotientGroup.mk' C
  have hπc : Continuous π := QuotientGroup.continuous_mk
  obtain ⟨D, hD⟩ := dhom S S' π hπc
  have hsym : ContinuousAt S.chart.symm 1 := S.chart.continuousAt_symm S.one_mem_target
  have hsym' : ContinuousAt S'.chart.symm 1 := S'.chart.continuousAt_symm S'.one_mem_target
  have hDs : Function.Surjective D := by
    have h1 : ∀ᶠ g in 𝓝 (1 : L), g ∈ S.chart.target ∧ D (S.chart.symm g) ∈ S'.chart.source := by
      refine Filter.Eventually.and S.target_mem_nhds ?_
      have h2 : Tendsto (fun g => D (S.chart.symm g)) (𝓝 1) (𝓝 (D (S.chart.symm 1))) :=
        (D.continuous.tendsto _).comp hsym.tendsto
      rw [symm_one' S, map_zero] at h2
      exact h2 S'.source_mem_nhds
    have h3 := (QuotientGroup.isOpenMap_coe (N := C)).image_mem_nhds h1
    have h5 : Tendsto S'.exp (𝓝 0) (𝓝 1) := by
      have := S'.continuous_exp.tendsto 0; rwa [S'.exp_zero] at this
    have h7 : ∀ᶠ Y in 𝓝 (0 : ES d'), Y ∈ LinearMap.range (D : ES d →ₗ[ℝ] ES d') := by
      filter_upwards [h5 h3, S'.source_mem_nhds] with Y hY hYs
      obtain ⟨g, ⟨hg1, hg2⟩, hg⟩ := hY
      refine ⟨S.chart.symm g, S'.injOn_exp hg2 hYs ?_⟩
      rw [← hg]
      change S'.exp (D (S.chart.symm g)) = π g
      rw [← hD, S.exp_symm hg1]
    have h4 : LinearMap.range (D : ES d →ₗ[ℝ] ES d') = ⊤ :=
      Submodule.eq_top_of_nonempty_interior' _ ⟨0, mem_interior_iff_mem_nhds.2 h7⟩
    exact LinearMap.range_eq_top.1 h4
  have hD0 : D X₀ = 0 := by
    refine exp_ext S' fun t => ?_
    rw [← map_smul, ← hD, smul_zero, S'.exp_zero]
    exact (QuotientGroup.eq_one_iff _).2 (MonoidHom.mem_ker.2 (h0 t))
  have hdim : d' < d := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (D : ES d →ₗ[ℝ] ES d')
    rw [LinearMap.range_eq_top.2 hDs, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    have h2 : LinearMap.ker (D : ES d →ₗ[ℝ] ES d') ≠ ⊥ := fun h => hX₀ (by
      have : X₀ ∈ LinearMap.ker (D : ES d →ₗ[ℝ] ES d') := hD0
      rw [h] at this; exact (Submodule.mem_bot ℝ).1 this)
    have h3 := Submodule.one_le_finrank_iff.2 h2
    omega
  have hQnull : Null (L ⧸ C) := ih d' hdim (L ⧸ C) hQN ⟨S'⟩
  obtain ⟨R₀, hR₀⟩ := (D : ES d →ₗ[ℝ] ES d').exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hDs)
  have hR : ∀ Y, D (R₀ Y) = Y := fun Y => LinearMap.congr_fun hR₀ Y
  have hRc : Continuous R₀ := R₀.continuous_of_finiteDimensional
  have hsec : Sec π fun h => S.exp (R₀ (S'.chart.symm h)) := by
    refine ⟨by simp [symm_one' S'], ?_⟩
    filter_upwards [S'.target_mem_nhds] with h hh
    refine ⟨by rw [hD, hR, S'.exp_symm hh], ?_⟩
    exact ContinuousAt.comp (f := fun h => S'.chart.symm h) (g := fun Y => S.exp (R₀ Y))
      (S.continuous_exp.comp hRc).continuousAt (S'.chart.continuousAt_symm hh)
  -- the kernel
  let C₀ : Subgroup C := Subgroup.connectedComponentOfOne C
  have hC₀ : (C₀ : Set C) = connectedComponent (1 : C) := rfl
  have hC₀c : IsClosed (C₀ : Set C) := by rw [hC₀]; exact isClosed_connectedComponent
  have hCl : LocallyCompactSpace C := hCc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hC₀l : LocallyCompactSpace C₀ := hC₀c.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hC₀n : ConnectedSpace C₀ := isConnected_iff_connectedSpace.1 (by rw [hC₀]; exact isConnected_connectedComponent)
  let j : C₀ →* L := C.subtype.comp C₀.subtype
  have hjc : Continuous j := continuous_subtype_val.comp continuous_subtype_val
  have hji : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hC₀N : NoSmallSubgroups C₀ := nss_inj j hjc hji hN
  obtain ⟨d'', ⟨S''⟩⟩ := nss_exp hC₀N
  obtain ⟨D'', hD''⟩ := dhom S'' S j hjc
  have hDi : Function.Injective D'' := by
    rw [injective_iff_map_eq_zero]
    intro X hX
    refine exp_ext S'' fun t => hji ?_
    rw [hD'', map_smul, hX, smul_zero, smul_zero, hD'', map_zero]
  have hdim'' : d'' < d := by
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := (D'' : ES d'' →ₗ[ℝ] ES d)) hDi
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    refine lt_of_le_of_ne h1 fun h2 => ?_
    have h3 : Function.Surjective D'' :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (D'' : ES d'' →ₗ[ℝ] ES d)) (by
        rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, h2])).1 hDi
    have h4 : (C : Set L) ∈ 𝓝 (1 : L) := by
      refine mem_of_superset S.target_mem_nhds fun g hg => ?_
      obtain ⟨X, hX⟩ := h3 (S.chart.symm g)
      have h5 : j (S''.exp X) = g := by rw [hD'', hX, S.exp_symm hg]
      rw [← h5]; exact (S''.exp X).1.2
    have h5 : IsOpen (C : Set L) := C.isOpen_of_mem_nhds h4
    have h6 : (C : Set L) = univ := IsClopen.eq_univ ⟨hCc, h5⟩ ⟨1, C.one_mem⟩
    obtain ⟨g, hg⟩ := hne
    exact hg (MonoidHom.mem_ker.1 (show g ∈ (C : Set L) by rw [h6]; trivial))
  have hCnull : Null C₀ := ih d'' hdim'' C₀ hC₀N ⟨S''⟩
  -- lifting
  intro f hf
  let φ : C(I × I, L ⧸ C) := ⟨fun z => π (f z), hπc.comp f.continuous⟩
  obtain ⟨f₁, h1, h2⟩ := hlp π hsec f ⟨1, hf⟩ φ _ (fun z => rfl)
    (hQnull φ fun z hz => by change π (f z) = 1; rw [hf z hz, map_one])
  have h2' : ∀ z, f₁ z ∈ C := fun z => (QuotientGroup.eq_one_iff _).1 (h2 z)
  obtain ⟨f₂, h3, h4, h5⟩ := ho_norm h1 hf
  have h6 : ∀ z, f₂ z ∈ C := fun z => by rw [h4]; exact C.mul_mem (C.inv_mem (h2' _)) (h2' z)
  let f₃ : I × I → C := fun z => ⟨f₂ z, h6 z⟩
  have hf₃ : Continuous f₃ := f₂.continuous.subtype_mk _
  have h7 : ∀ z, f₃ z ∈ C₀ := by
    intro z
    have a1 : IsPreconnected (range f₃) := isPreconnected_range hf₃
    have a2 : (1 : C) ∈ range f₃ := ⟨(0, 0), Subtype.ext (h5 _ (Or.inl rfl))⟩
    exact a1.subset_connectedComponent a2 ⟨z, rfl⟩
  let f₄ : C(I × I, C₀) := ⟨fun z => ⟨f₃ z, h7 z⟩, hf₃.subtype_mk _⟩
  have h8 := (hCnull f₄ fun z hz => Subtype.ext (Subtype.ext (h5 z hz))).map ⟨j, hjc⟩
  have e1 : ContinuousMap.comp ⟨j, hjc⟩ f₄ = f₂ := ContinuousMap.ext fun z => rfl
  have e2 : ContinuousMap.comp ⟨j, hjc⟩ (ContinuousMap.const (I × I) (1 : C₀)) = ContinuousMap.const (I × I) (1 : L) :=
    ContinuousMap.ext fun z => rfl
  rw [e1, e2] at h8
  exact h3.trans h8
end Pi2
end
end

/-! ### Part: Main -/
section
open Set Filter Topology unitInterval Module
open scoped Topology.Homotopy

noncomputable section
namespace Pi2
open HSFormal.GY HSFormal

/-- Cartan's criterion: a degenerate Killing form gives an abelian ideal. -/
lemma ab_ideal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {β : Bil E} (h : IsL β) (hn : ¬ (kil β).Nondegenerate) :
    ∃ a : Submodule ℝ E, a ≠ ⊥ ∧ (∀ x, ∀ y ∈ a, ap β x y ∈ a) ∧ ∀ x ∈ a, ∀ y ∈ a, ap β x y = 0 := by
  let i1 : LieRing E :=
    { (inferInstance : AddCommGroup E) with
      bracket := fun x y => ap β x y
      add_lie := fun x y z => by change ap β (x + y) z = _; simp
      lie_add := fun x y z => map_add _ _ _
      lie_self := h.alt
      leibniz_lie := h.jac }
  let i2 : LieAlgebra ℝ E := { (inferInstance : Module ℝ E) with lie_smul := fun c x y => map_smul _ _ _ }
  by_contra! hc
  have h1 : LieAlgebra.HasTrivialRadical ℝ E := by
    rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
    intro J hJ
    by_contra hne
    obtain ⟨x, hx, y, hy, h2⟩ := hc J.toSubmodule (fun h => hne (by simpa using h)) fun x y hy => J.lie_mem hy
    have h3 : ⁅(⟨x, hx⟩ : J), (⟨y, hy⟩ : J)⁆ = 0 := trivial_lie_zero _ _ _ _
    exact h2 (congrArg Subtype.val h3)
  have h2 : LieAlgebra.IsKilling ℝ E := inferInstance
  have h3 := LieAlgebra.IsKilling.killingForm_nondegenerate ℝ E
  exact hn h3

lemma exp_stable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] (T : End E) (a : Submodule ℝ E) (h : ∀ v ∈ a, T v ∈ a) :
    ∀ v ∈ a, NormedSpace.exp T v ∈ a := by
  intro v hv
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T
  have h2 := (ContinuousLinearMap.apply ℝ E v).hasSum h1
  refine a.closed_of_finiteDimensional.mem_of_tendsto h2 (Eventually.of_forall fun s => ?_)
  refine a.sum_mem fun n _ => ?_
  have h3 : ∀ n : ℕ, (T ^ n) v ∈ a := fun n => by
    induction n with
    | zero => simpa using hv
    | succ n ih => rw [pow_succ']; exact h _ ih
  exact a.smul_mem _ (h3 n)

lemma conn_induct {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [ConnectedSpace L]
    (N : Subgroup L) (h : (N : Set L) ∈ 𝓝 (1 : L)) : ∀ g, g ∈ N := by
  have h5 : IsOpen (N : Set L) := N.isOpen_of_mem_nhds h
  have h6 : (N : Set L) = univ := IsClopen.eq_univ ⟨N.isClosed_of_isOpen h5, h5⟩ ⟨1, N.one_mem⟩
  exact fun g => show g ∈ (N : Set L) by rw [h6]; trivial

theorem main (d : ℕ) : ∀ (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [T2Space L] [LocallyCompactSpace L] [ConnectedSpace L], NoSmallSubgroups L →
    Nonempty (LocalExpStructure L (ES d)) → Null L := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro L _ _ _ _ _ _ hN ⟨S⟩
    by_cases hn : (kil (brk S)).Nondegenerate
    · exact semi_null S hn
    obtain ⟨a, ha0, haI, haA⟩ := ab_ideal (brk_L S) hn
    obtain ⟨X₀, hX₀, hX₀0⟩ := (Submodule.ne_bot_iff _).1 ha0
    have hst : ∀ g, ∀ v ∈ a, (S.Ad g : End (ES d)) v ∈ a := by
      let N : Subgroup L :=
        { carrier := {g | (∀ v ∈ a, (S.Ad g : End (ES d)) v ∈ a) ∧ ∀ v ∈ a, (S.Ad g⁻¹ : End (ES d)) v ∈ a}
          one_mem' := ⟨fun v hv => by simpa using hv, fun v hv => by simpa using hv⟩
          mul_mem' := fun {x y} hx hy => ⟨fun v hv => by
            rw [map_mul, Units.val_mul]; exact hx.1 _ (hy.1 v hv), fun v hv => by
            rw [mul_inv_rev, map_mul, Units.val_mul]; exact hy.2 _ (hx.2 v hv)⟩
          inv_mem' := fun {x} hx => ⟨hx.2, by rw [inv_inv]; exact hx.1⟩ }
      have hN1 : (N : Set L) ∈ 𝓝 (1 : L) := by
        refine mem_of_superset S.target_mem_nhds fun g hg => ?_
        have h1 : ∀ X : ES d, ∀ v ∈ a, (S.Ad (S.exp X) : End (ES d)) v ∈ a := fun X v hv => by
          rw [S.Ad_exp]; exact exp_stable _ a (fun v hv => haI X v hv) v hv
        rw [← S.exp_symm hg]
        exact ⟨h1 _, by rw [← S.exp_neg]; exact h1 _⟩
      exact fun g => (conn_induct N hN1 g).1
    by_cases h1 : ∃ g, ∃ v ∈ a, (S.Ad g : End (ES d)) v ≠ v
    · -- the action on `a`
      let p : L →* (a →L[ℝ] a) :=
        { toFun := fun g => ((S.Ad g : End (ES d)).comp a.subtypeL).codRestrict a fun v => hst g v v.2
          map_one' := by ext v; simp
          map_mul' := fun x y => by ext v; simp }
      have hp : Continuous p := by
        refine continuous_clm_apply.2 fun v => ?_
        exact ((S.continuous_Ad.clm_apply continuous_const)).subtype_mk _
      refine step (R := a →L[ℝ] a) S hN ih p hp hX₀0 (fun t => ?_) ?_
      · refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
        change (S.Ad (S.exp (t • X₀)) : End (ES d)) v = v
        rw [S.Ad_exp]
        exact exp_of_zero (haA _ (a.smul_mem t hX₀) v v.2)
      · obtain ⟨g, v, hv, hne⟩ := h1
        exact ⟨g, fun h => hne (congrArg (fun T : a →L[ℝ] a => ((T ⟨v, hv⟩ : a) : ES d)) h)⟩
    push Not at h1
    have hz : S.ad X₀ = 0 := by
      ext1 Y
      have h2 : ap (brk S) Y X₀ = 0 := by
        have h3 := fix_small (W := ES d)
        obtain ⟨δ, hδ, h⟩ := h3
        have h4 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖t • S.ad Y‖ < δ := by
          refine nhdsWithin_le_nhds ?_
          have : Continuous fun t : ℝ => ‖t • S.ad Y‖ := by fun_prop
          have h2 := this.tendsto 0
          simp only [zero_smul, norm_zero] at h2
          exact h2 (gt_mem_nhds hδ)
        obtain ⟨t, ht, ht0⟩ := (h4.and self_mem_nhdsWithin).exists
        have h5 := h _ ht X₀ (by rw [← S.Ad_exp_smul]; exact h1 _ _ hX₀)
        rw [ContinuousLinearMap.smul_apply] at h5
        exact (smul_eq_zero.1 h5).resolve_left ht0
      have h3 := (brk_L S).anti X₀ Y
      rw [h2, neg_zero] at h3; exact h3
    by_cases h2 : ∃ g, (S.Ad g : End (ES d)) ≠ 1
    · refine step S hN ih (S.AdHom) S.continuous_Ad hX₀0 (fun t => ?_) h2
      change (S.Ad (S.exp (t • X₀)) : End (ES d)) = 1
      rw [S.Ad_exp, map_smul, hz, smul_zero, NormedSpace.exp_zero]
    push Not at h2
    have hce : ∀ g X, g * S.exp X = S.exp X * g := fun g X => by
      have h3 := S.Ad_spec g X
      rw [h2] at h3
      exact mul_inv_eq_iff_eq_mul.1 h3
    refine abel_null S fun x y => ?_
    have h3 := conn_induct (Subgroup.centralizer {x}) (mem_of_superset S.target_mem_nhds fun g hg => by
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, ← S.exp_symm hg]
      first | exact hce x _ | exact (hce x _).symm) y
    rw [Subgroup.mem_centralizer_singleton_iff] at h3
    first | exact h3 | exact h3.symm

/-- **Cartan**: `π₂` of a connected locally compact group without small subgroups is trivial. -/
theorem pi_two (L : Type) [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [T2Space L] [LocallyCompactSpace L] [ConnectedSpace L] (hN : NoSmallSubgroups L) :
    Subsingleton (π_ 2 L (1 : L)) := by
  obtain ⟨d, hS⟩ := nss_exp hN
  have hnull : Null L := main d L hN hS
  have key : ∀ f : GenLoop (Fin 2) L 1, GenLoop.Homotopic f GenLoop.const := by
    intro f
    let e : C(I × I, Fin 2 → I) := ⟨fun z => ![z.1, z.2], by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd⟩
    have he : ∀ z ∈ bd, e z ∈ Cube.boundary (Fin 2) := by
      rintro ⟨x, y⟩ hz
      rcases hz with h | h | h | h
      · exact ⟨0, Or.inl h⟩
      · exact ⟨0, Or.inr h⟩
      · exact ⟨1, Or.inl h⟩
      · exact ⟨1, Or.inr h⟩
    obtain ⟨H, h0, h1, hb⟩ := ho_rel (hnull (f.1.comp e) fun z hz => f.2 _ (he z hz))
      (fun z hz => f.2 _ (he z hz))
    refine ⟨{ toFun := fun q => H (q.1, (q.2 0, q.2 1))
              continuous_toFun := by
                refine H.continuous.comp (continuous_fst.prodMk (Continuous.prodMk ?_ ?_))
                · exact (continuous_apply 0).comp continuous_snd
                · exact (continuous_apply 1).comp continuous_snd
              map_zero_left := fun y => ?_
              map_one_left := fun y => ?_
              prop' := fun t y hy => ?_ }⟩
    · rw [h0]
      change f.1 ![y 0, y 1] = f.1 y
      congr 1; ext i; fin_cases i <;> rfl
    · rw [h1]; simp
    · have h2 : ((y 0, y 1) : I × I) ∈ bd := by
        obtain ⟨i, hi⟩ := hy
        fin_cases i
        · rcases hi with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases hi with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
      change H (t, (y 0, y 1)) = f.1 y
      rw [hb t _ h2]; exact (f.2 y hy).symm
  refine ⟨fun x y => ?_⟩
  induction x using Quotient.inductionOn with
  | _ f =>
    induction y using Quotient.inductionOn with
    | _ g => exact Quotient.sound ((key f).trans (key g).symm)
end Pi2
end
end

/-- `π₂` of every connected locally compact Hausdorff group without small subgroups is trivial. -/
theorem OMA.solution : OMA.R_mo_289631_R1.H3 := by
  intro L _ _ _ _ _ _ h
  exact Pi2.pi_two L h
