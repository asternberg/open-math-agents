import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

/-!
# Change of parallel frames at a boundary point
Source https://mathoverflow.net/questions/463787
Credit: @asternberg

Use ambient normal coordinates at the base point. Work in the frame
obtained by radial parallel transport. Its connection form is A, with
convention ∇ = d + A. The columns of P are the radial frame expressed
in the broken parallel frame. Thus dP(v) = P A(dψ(v)) in the directions
in which the broken frame is parallel. Transpose if the starting frame
index is written first.

E is the boundary coordinate space, V the ambient normal coordinate
space, and ψ the Fermi-to-normal change. B can be the algebra of
complex matrices with an operator norm. Only two derivatives of the
frames and coordinates, and one of the connection, are used.
-/
namespace OMA.S_mo_463787
noncomputable section
open Filter Topology Asymptotics
variable {E V B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedRing B] [NormedAlgebra ℝ B]

def curvature (A : V → V →L[ℝ] B) (u v : V) :=
  fderiv ℝ A 0 u v - fderiv ℝ A 0 v u + (A 0 u * A 0 v - A 0 v * A 0 u)

def transport (A : V → V →L[ℝ] B) (ψ : E × ℝ → V) (P : E × ℝ → B)
    (x v : E × ℝ) : Prop :=
  fderiv ℝ P x v = P x * A (ψ x) (fderiv ℝ ψ x v)

theorem main : ∀ (A : V → V →L[ℝ] B) (ψ : E × ℝ → V) (P : E × ℝ → B),
    ContDiffAt ℝ 1 A 0 → ContDiffAt ℝ 2 ψ 0 → ContDiffAt ℝ 2 P 0 →
    ψ 0 = 0 → P 0 = 1 →
    (∀ u : V, ∀ᶠ t : ℝ in 𝓝[≥] 0, A (t • u) u = 0) →
    (∀ z : E, ∀ᶠ t : ℝ in 𝓝[≥] 0, transport A ψ P (t • (z,0)) (z,0)) →
    (∀ z : E, ∀ a : ℝ, 0 ≤ a → ∀ r : ℝ, ∀ᶠ t : ℝ in 𝓝[≥] 0,
      transport A ψ P (t • (z,a)) (0,r)) →
    fderiv ℝ P 0 = 0 ∧
    ∀ (z : E) (a : ℝ), 0 ≤ a →
      let C := curvature A (fderiv ℝ ψ 0 (z,0)) (fderiv ℝ ψ 0 (0,a))
      fderiv ℝ (fderiv ℝ P) 0 (z,a) (z,a) = C ∧
      deriv (fun t : ℝ => P (t • (z,a))) 0 = 0 ∧
      deriv (deriv (fun t : ℝ => P (t • (z,a)))) 0 = C ∧
      (fun t : ℝ => P (t • (z,a)) - (1 + ((2:ℝ)⁻¹ * t^2) • C)) =o[𝓝 0]
        (fun t : ℝ => t^2) := by
  sorry
end
end OMA.S_mo_463787
