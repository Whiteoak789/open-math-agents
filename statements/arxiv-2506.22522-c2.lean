-- corrects: arxiv-2506.22522
import Mathlib

/-!
# Is there a tensor norm that preserves unconditional bases?

Source: https://arxiv.org/abs/2506.22522 (version 2), abstract: "We say that α preserves
unconditionality if, for every pair of Banach spaces E and F with unconditional Schauder bases
(USBs), the completion E ⊗_α F also admits a USB. [...] the existence of a tensor norm α with this
property remains an open question." The question is older: it is Question 1.1 (due to Diestel) of
Defant and Pérez-García, "A tensor norm preserving unconditionality for L_p-spaces" (2008).

**What was wrong.** The statement was Lemma 1 of Section 3, a classical criterion for unconditional
convergence of a series. Tensor norms did not appear.

**What changed.** The open question is stated, in the form that such a tensor norm exists. The
source does not say which answer is expected. A proof that there is none is a disproof of this
statement.

Notes.
* A tensor norm gives a norm on E ⊗ F for all pairs of Banach spaces (real or complex). It is a
  reasonable crossnorm: α(x ⊗ y) ≤ ‖x‖ ‖y‖ and |(f ⊗ g)(u)| ≤ ‖f‖ ‖g‖ α(u) (Section 2.3.3 of the
  source). The second inequality implies that α(u) = 0 only for u = 0.
* A tensor norm is uniform: α((S ⊗ T) u) ≤ ‖S‖ ‖T‖ α(u). This is the metric mapping property, as
  usual for bounded operators S : E → E' and T : F → F' between different spaces. Without it the
  norms for different spaces would not be related.
* The completion is a Banach space G with an isometric linear map from E ⊗ F onto a dense subspace.
  It is unique up to isometry.
* An unconditional Schauder basis is a sequence such that each vector has a unique expansion, and
  the expansion converges unconditionally (Section 1.2.1 of the source). `HasSum` is unconditional
  convergence. So the spaces in question have infinite dimension. The basis of G need not be made of
  the products of the basis vectors of E and F.
-/

namespace OMA.S_arxiv_2506_22522_c2

open scoped TensorProduct

/-- A uniform reasonable crossnorm on the class of all Banach spaces over 𝕜. -/
structure TensorNorm (𝕜 : Type) [RCLike 𝕜] where
  /-- The norm on the tensor product of E and F. -/
  α : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F], E ⊗[𝕜] F → ℝ
  add_le : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (u v : E ⊗[𝕜] F),
    α E F (u + v) ≤ α E F u + α E F v
  smul_eq : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (c : 𝕜) (u : E ⊗[𝕜] F),
    α E F (c • u) = ‖c‖ * α E F u
  tmul_le : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F] (x : E) (y : F),
    α E F (x ⊗ₜ[𝕜] y) ≤ ‖x‖ * ‖y‖
  dual_le : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (f : E →L[𝕜] 𝕜) (g : F →L[𝕜] 𝕜) (u : E ⊗[𝕜] F),
    ‖TensorProduct.lid 𝕜 𝕜 (TensorProduct.map (f : E →ₗ[𝕜] 𝕜) (g : F →ₗ[𝕜] 𝕜) u)‖ ≤
      ‖f‖ * ‖g‖ * α E F u
  uniform : ∀ (E F E' F' : Type)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [CompleteSpace F']
    (S : E →L[𝕜] E') (T : F →L[𝕜] F') (u : E ⊗[𝕜] F),
    α E' F' (TensorProduct.map (S : E →ₗ[𝕜] E') (T : F →ₗ[𝕜] F') u) ≤ ‖S‖ * ‖T‖ * α E F u

/-- The space has an unconditional Schauder basis. -/
def HasUnconditionalBasis (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Prop :=
  ∃ b : ℕ → E, ∀ x : E, ∃! c : ℕ → 𝕜, HasSum (fun m => c m • b m) x

/-- For all Banach spaces E and F with unconditional bases, the completion of E ⊗ F for the given
tensor norm has an unconditional basis. -/
def PreservesUnconditionality (𝕜 : Type) [RCLike 𝕜] (N : TensorNorm 𝕜) : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
    HasUnconditionalBasis 𝕜 E → HasUnconditionalBasis 𝕜 F →
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace 𝕜 G) (_ : CompleteSpace G)
      (j : E ⊗[𝕜] F →ₗ[𝕜] G),
      (∀ u, ‖j u‖ = N.α E F u) ∧ DenseRange j ∧ HasUnconditionalBasis 𝕜 G

/-- There is a tensor norm that preserves unconditionality. -/
theorem main : ∀ (𝕜 : Type) [RCLike 𝕜], ∃ N : TensorNorm 𝕜, PreservesUnconditionality 𝕜 N := by
  sorry

end OMA.S_arxiv_2506_22522_c2
