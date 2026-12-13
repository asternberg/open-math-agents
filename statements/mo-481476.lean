import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-!
# A finite search for explicit parallelizations of Milnor seven-spheres
Source https://mathoverflow.net/questions/481476
Credit: @asternberg

For the sphere bundle with clutching u ↦ (v ↦ u^h v u^j), put
m = |h| + |j|. Over (s,y) in S^4 in R × H take the unit sphere
of the image of the following rank four orthogonal projector.
Its numerator in 4 by 4 blocks is
  ((1+s)^m I, L(y)^T ; L(y), (1-s)^m I)
and its denominator is (1+s)^m + (1-s)^m.
Here L(y)v = y^[h] v y^[j], using conjugates for negative powers.
Use the tangent projector P of this compact real algebraic model
in R^13. The known parallelizability only guarantees termination.

The result works for any such compact embedded manifold. Enumerate
rational centers c and rational rectangular matrices A in Euclidean
coordinates. A code is a finite list of pairs of indices and rational
squared radii. The entire test is semialgebraic for semialgebraic M, P.
Its input does not include a preexisting frame or any approximations
to one. Once a code passes, the formula uses only P and the code.
-/
namespace OMA.S_mo_481476
noncomputable section
open Set Topology Filter
open scoped ContDiff RealInnerProductSpace
abbrev Mat (D F : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := D →L[ℝ] F
abbrev Label := ℕ × ℚ × ℕ
variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
def area (c : ℕ → F) (i : Label) : Set F := {x | ‖x - c i.1‖ ^ 2 < (i.2.1:ℝ)}
def weight (c : ℕ → F) (i : Label) (x : F) : ℝ :=
  expNegInvGlue ((i.2.1:ℝ) - ‖x - c i.1‖ ^ 2)
def test (M : Set F) (P : F → Mat F F) (c : ℕ → F) (A : ℕ → Mat D F)
    (s : Finset Label) : Prop :=
  ∀ x ∈ M, (∃ i ∈ s, x ∈ area c i) ∧
    ∀ v : D, v ≠ 0 → ∃ y : F, ∀ i ∈ s, x ∈ area c i → 0 < ⟪y, P x (A i.2.2 v)⟫
def formula (P : F → Mat F F) (c : ℕ → F) (A : ℕ → Mat D F)
    (s : Finset Label) (x : F) : Mat D F :=
  ∑ i ∈ s, weight c i x • (P x).comp (A i.2.2)
def frame (M : Set F) (P : F → Mat F F) (f : F → Mat D F) : Prop :=
  ∀ x ∈ M, Function.Injective (f x) ∧
    LinearMap.range (f x).toLinearMap = LinearMap.range (P x).toLinearMap

theorem main : ∀ (D F : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (M : Set F) (P : F → Mat F F)
    (c : ℕ → F) (A : ℕ → Mat D F), IsCompact M → ContDiffOn ℝ ∞ P M →
    (∀ x ∈ M, ∀ w, P x (P x w) = P x w) →
    (∀ x ∈ M, Module.finrank ℝ (LinearMap.range (P x).toLinearMap) = Module.finrank ℝ D) →
    DenseRange c → DenseRange A →
    ((∃ f : F → Mat D F, ContinuousOn f M ∧ frame M P f) → ∃ s, test M P c A s) ∧
    (∀ s, test M P c A s → ContDiffOn ℝ ∞ (formula P c A s) M ∧
      frame M P (formula P c A s)) := by
  sorry
end
end OMA.S_mo_481476
