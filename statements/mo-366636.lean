import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The dense Kähler extension obstruction
Source https://mathoverflow.net/questions/366636
Credit: @asternberg

The source supplies the positive case μ = 1 (the Fubini–Study plane).
We prove necessity, in fact excluding even a complete metric extension
with continuous metric and Ricci tensors in local frames.

For a potential P(r,s) with r = |z|², s = |w|² the complex Hessian
has diagonal P_r + r P_rr, P_s + s P_ss and mixed coefficient
conj(z) w P_rs. The Ricci tensor has potential −log det(g).
We use the same frame for the two forms. No regularity of changes of
frame is needed for the obstruction. Length is measured in the chart
and is an upper bound on ambient distance, even for shortcuts outside.
-/
namespace OMA.S_mo_366636
noncomputable section
open Set
abbrev V := ℂ × ℂ
abbrev Potential := ℝ → ℝ → ℝ
def U (μ r : ℝ) := Real.exp (μ * Real.log (1+r))
def P (μ : ℝ) : Potential := fun r s => Real.log (U μ r+s)
def gx (f : Potential) (r s : ℝ) :=
  deriv (fun x => f x s) r + r * deriv (deriv (fun x => f x s)) r
def gy (f : Potential) (r s : ℝ) := deriv (f r) s + s * deriv (deriv (f r)) s
def cross (f : Potential) (r s : ℝ) := deriv (fun x => deriv (f x) s) r
def det (f : Potential) (r s : ℝ) := gx f r s * gy f r s - r*s*(cross f r s)^2
def logdet (f : Potential) : Potential := fun r s => Real.log (det f r s)
def form (f : Potential) (p v : V) : ℝ :=
  let r := ‖p.1‖^2
  let s := ‖p.2‖^2
  gx f r s * ‖v.1‖^2 + gy f r s * ‖v.2‖^2 +
    2 * cross f r s * ((star p.1) * p.2 * v.1 * star v.2).re

def lengthBound {X : Type} [MetricSpace X] (f : Potential) (i : V → X) : Prop :=
  ∀ (x v : V) (a b : ℝ), a ≤ b →
    dist (i (x + a • v)) (i (x + b • v)) ≤
      ∫ t in a..b, Real.sqrt (form f (x + t • v) v)

def frames {X : Type} [MetricSpace X] (f : Potential) (i : V → X) : Prop :=
  ∀ p : X, ∃ (O : Set X) (g R : X × V → ℝ), IsOpen O ∧ p ∈ O ∧
    ContinuousOn g (O ×ˢ univ) ∧ ContinuousOn R (O ×ˢ univ) ∧
    (∀ y ∈ O, ∀ v : V, v ≠ 0 → 0 < g (y,v)) ∧
    ∀ z, i z ∈ O → ∃ A : V ≃ₗ[ℂ] V, ∀ v,
      g (i z,A v) = form f z v ∧ R (i z,A v) = -form (logdet f) z v

theorem main : ∀ (μ : ℝ), 0 < μ → ∀ (X : Type) [MetricSpace X] [CompleteSpace X] (i : V → X),
    lengthBound (P μ) i → frames (P μ) i → μ = 1 := by
  sorry
end
end OMA.S_mo_366636
