import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sign of curvature can descend when the given metric does not
Source https://mathoverflow.net/questions/433699
Credit: @asternberg

Use the universal cylinder covering by the plane. Write a conformal
metric as exp(2u)(dx² + dy²). In the translation atlas, smooth metrics
of this form on the quotient are specified by functions v whose lift
is smooth. The formula for Gaussian curvature in these isothermal
coordinates is the negative Euclidean Laplacian of the log length
factor times the reciprocal area factor.

We allow a nonconstant change of log length after m turns. The
construction is finite, even though the cover has infinitely many
sheets. It gives the full curvature density identity and sign tests.
-/
namespace OMA.S_mo_433699
noncomputable section
open scoped ContDiff
abbrev P := ℝ × ℝ
def e : P := (1,0)
abbrev Cylinder := AddCircle e
def q (p : P) : Cylinder := p
def D2 (f : ℝ → ℝ) := deriv (deriv f) 0
def lap (u : P → ℝ) (p : P) :=
  D2 (fun t => u (p.1+t,p.2)) + D2 (fun t => u (p.1,p.2+t))
def scale (u : P → ℝ) (p : P) := Real.exp (2*u p)
def K (u : P → ℝ) (p : P) := -lap u p / scale u p
def turn (i : ℕ) (p : P) : P := (p.1+i,p.2)
def mean (u : P → ℝ) (m : ℕ) (a b : ℝ) (p : P) :=
  (m:ℝ)⁻¹ * ((∑ i ∈ Finset.range m, u (turn i p)) - p.1*(a+b*p.2))
def metric (v : Cylinder → ℝ) (x : Cylinder) (u w : P) :=
  Real.exp (2*v x) * (u.1*w.1+u.2*w.2)
def family (c : ℝ) (p : P) := p.1*p.2+c*p.2^2

theorem main : SimplyConnectedSpace P ∧ IsCoveringMap q ∧ Function.Surjective q ∧
    ¬ Function.Injective q ∧
    (∀ (m : ℕ) (_ : 0<m) (a b : ℝ) (u : P → ℝ), ContDiff ℝ ∞ u →
      (∀ p, u (turn m p) = u p + (a+b*p.2)) →
      ∃ v : Cylinder → ℝ, Continuous v ∧ ContDiff ℝ ∞ (v ∘ q) ∧
      v ∘ q = mean u m a b ∧
      (∀ (x : Cylinder) (z : P), z ≠ 0 → 0 < metric v x z z) ∧
      (∃ κ : Cylinder → ℝ, K (v ∘ q) = κ ∘ q) ∧
      (∀ p, K (v ∘ q) p * scale (v ∘ q) p =
        (m:ℝ)⁻¹ * ∑ i ∈ Finset.range m, K u (turn i p) * scale u (turn i p)) ∧
      ((∀ p, K u p > 0) → ∀ p, K (v ∘ q) p > 0) ∧
      ((∀ p, K u p < 0) → ∀ p, K (v ∘ q) p < 0) ∧
      ((∀ p, K u p = 0) → ∀ p, K (v ∘ q) p = 0)) ∧
    (∀ c : ℝ, ContDiff ℝ ∞ (family c) ∧
      (∀ p, family c (turn 1 p) = family c p + (0+1*p.2)) ∧
      (¬ ∃ w : Cylinder → ℝ, scale (family c) = w ∘ q) ∧
      (∀ p, K (family c) p = -(2*c) / scale (family c) p) ∧
      (∀ p, mean (family c) 1 0 1 p = c*p.2^2)) := by
  sorry
end
end OMA.S_mo_433699
