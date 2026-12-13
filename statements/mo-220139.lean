import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# When do isometries extend to a bounded linear representation?
Source https://mathoverflow.net/questions/220139
Credit: @asternberg

Use the Riemannian notion of isometry (preservation of the tangent
inner product) and a smooth topological embedding. The target in the
question is B(H). The test below requires no uniform bound in g.
The finite sums can be tested using only the scalar Gram kernel of
an ordinary embedding. The action need not be compact or proper.
-/
namespace OMA.S_mo_220139
noncomputable section
open scoped Manifold RealInnerProductSpace ContDiff
variable {M H G : Type} [Group G] [MulAction G M]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def extendsAction (G : Type) [Group G] [MulAction G M] (f : M → H) : Prop :=
  ∃ ρ : G → H →L[ℝ] H, (∀ y, ρ 1 y = y) ∧
    (∀ g h y, ρ (g*h) y = ρ g (ρ h y)) ∧ ∀ g x, ρ g (f x) = f (g • x)

def bounded (G : Type) [Group G] [MulAction G M] (f : M → H) : Prop :=
  ∀ g : G, ∃ C : ℝ, ∀ a : M →₀ ℝ,
    ‖a.sum (fun x t => t • f (g • x))‖ ≤ C * ‖a.sum (fun x t => t • f x)‖

def gram (G : Type) [Group G] [MulAction G M] (f : M → H) : Prop :=
  ∀ (g : G) x y, ⟪f (g • x), f (g • y)⟫ = ⟪f x, f y⟫

def orthogonalAction (G : Type) [Group G] [MulAction G M] [TopologicalSpace G] (f : M → H) : Prop :=
  ∃ ρ : G → H →L[ℝ] H, (∀ y, ρ 1 y = y) ∧
    (∀ g h y, ρ (g*h) y = ρ g (ρ h y)) ∧ (∀ g x, ρ g (f x) = f (g • x)) ∧
    (∀ g u v, ⟪ρ g u, ρ g v⟫ = ⟪u, v⟫) ∧ ∀ y, Continuous fun g => ρ g y

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

def realizes (b : M → E → E → ℝ) (f : M → H) : Prop :=
  ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ f ∧ Topology.IsEmbedding f ∧
    ∀ x (u v : E), inner ℝ (E := H) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) f x u) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) f x v) = b x u v

theorem main : ∀ (M G H : Type) [Group G] [MulAction G M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H],
    (∀ f : M → H, extendsAction G f ↔ bounded G f) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace M] [ChartedSpace E M] (b : M → E → E → ℝ),
      ((∃ f : M → H, realizes b f ∧ extendsAction G f) ↔
        ∃ f : M → H, realizes b f ∧ bounded G f) ∧
      ∀ [TopologicalSpace G] [ContinuousSMul G M],
        (∃ f : M → H, realizes b f ∧ orthogonalAction G f) ↔
          ∃ f : M → H, realizes b f ∧ gram G f := by
  sorry
end
end OMA.S_mo_220139
