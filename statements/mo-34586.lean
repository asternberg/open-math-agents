import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# A constant-matrix test for flatness of the normal bundle
Source https://mathoverflow.net/questions/34586
Credit: @asternberg

For an embedded submanifold take P(x) to be orthogonal projection
on the normal plane at x. The argument works for any smooth field
of projections of the indicated rank. Use the standard parallel
atlas description of a flat connection, i.e. local smooth frames
with locally constant changes of basis. Holonomy is unrestricted.

Use an open neighborhood U i for each center i, and locally constant
invertible change matrices g j i on overlaps. The test uses only one
constant matrix C i per patch. For each nonzero vector in a model
fibre the predictions from ALL patches at a point, after change of
coordinates and normal projection, must lie in one open half-space.
No unknown differentiable matrix field or differential equation
occurs in this test.
-/
namespace OMA.S_mo_34586
noncomputable section
open Set Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

abbrev Mat (D F : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := D →L[ℝ] F
variable {E M D F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def cover (U : M → Set M) := ∀ i, IsOpen (U i) ∧ i ∈ U i
def cocycle (U : M → Set M) (g : M → M → M → Mat D D) : Prop :=
  (∀ i j x, x ∈ U i → x ∈ U j → ∀ᶠ y in 𝓝 x, g j i y = g j i x) ∧
  (∀ i x, x ∈ U i → ∀ v, g i i x v = v) ∧
  ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → ∀ v,
    g k j x (g j i x v) = g k i x v

def flat (E D : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup D] [NormedSpace ℝ D] (P : M → Mat F F) :=
  ∃ (U : M → Set M) (g : M → M → M → Mat D D) (f : M → M → Mat D F),
    cover U ∧ cocycle U g ∧
    (∀ i, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,Mat D F) ∞ (f i) (U i)) ∧
    (∀ i x, x ∈ U i → Function.Injective (f i x) ∧
      LinearMap.range (f i x).toLinearMap = LinearMap.range (P x).toLinearMap) ∧
    ∀ i j x, x ∈ U i → x ∈ U j → ∀ v, f j x (g j i x v) = f i x v

def test (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] (P : M → Mat F F) :=
  ∃ (U : M → Set M) (g : M → M → M → Mat D D) (C : M → Mat D F),
    cover U ∧ cocycle U g ∧
    ∀ i x, x ∈ U i → ∀ v : D, v ≠ 0 → ∃ y : F, ∀ j, x ∈ U j →
      0 < ⟪y,P x (C j (g j i x v))⟫

theorem main : ∀ (E M D F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
   [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
   [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
   [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
   [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
   (P : M → Mat F F), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Mat F F) ∞ P →
   (∀ x v, P x (P x v) = P x v) →
   (∀ x, Module.finrank ℝ (LinearMap.range (P x).toLinearMap) = Module.finrank ℝ D) →
   (flat E D P ↔ test D P) := by
  sorry
end
end OMA.S_mo_34586
