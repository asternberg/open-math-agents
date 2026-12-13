import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A numerical obstruction to testing unique continuation
Source https://mathoverflow.net/questions/236518
Credit: @asternberg

Use the standard finite-information model. The only variable input is a
nonnegative real scalar supplied by rational approximations of requested
accuracy. A terminating decision must be locally constant on valid names.

Both equations are on the connected flat two-torus with periods 2π.
For elliptic = true the operator is -Δ+1. For false it is ∂t-∂xx+1.
The right side is semilinear, with a fixed smooth spatial coefficient and
a square root of the absolute value. This concerns the unrestricted
question. No negative assertion about a linear-only class is intended.
-/
namespace OMA.S_mo_236518
noncomputable section
open Set Filter Topology Real
open scoped ContDiff
abbrev Field := ℝ × ℝ → ℝ
def B (x : ℝ) := expNegInvGlue (sin x)
def G (x : ℝ) := (sin x)⁻¹ ^ 2 * cos x
def coeff (x : ℝ) := B x - 2 * deriv (deriv B) x - 2 * (G x)^2 * B x
def op (e : Bool) (u : Field) (x t : ℝ) : ℝ :=
  u (x,t) - deriv (deriv (fun z => u (z,t))) x +
  if e then -(deriv (deriv (fun z => u (x,z))) t) else deriv (fun z => u (x,z)) t
def solves (e : Bool) (a : ℝ) (u : Field) : Prop :=
  ContDiff ℝ ∞ u ∧
  (∀ t, Function.Periodic (fun x => u (x,t)) (2*π)) ∧
  (∀ x, Function.Periodic (fun t => u (x,t)) (2*π)) ∧
  ∀ x t, op e u x t = a * coeff x * √|u (x,t)|
def same (strong : Bool) (u v : Field) : Prop :=
  ∃ p : ℝ × ℝ, if strong then ∀ n, iteratedFDeriv ℝ n u p = iteratedFDeriv ℝ n v p
    else u =ᶠ[𝓝 p] v
def ucp (e strong : Bool) (a : ℝ) : Prop :=
  ∀ u v, solves e a u → solves e a v → same strong u v → u = v

def name (q : ℕ → ℚ) (a : ℝ) : Prop := ∀ n, |(q n : ℝ) - a| ≤ 1 / ((n:ℝ)+1)
def decision (T : ℝ → Prop) (d : (ℕ → ℚ) → Prop) : Prop :=
  (∀ a, 0 ≤ a → ∀ q, name q a → (d q ↔ T a)) ∧
  (∀ a, 0 ≤ a → ∀ q, name q a → ∃ N : ℕ, ∀ b, 0 ≤ b → ∀ r, name r b →
    (∀ k ≤ N, r k = q k) → (d r ↔ d q))

theorem main : ContDiff ℝ ∞ coeff ∧ ∀ e strong,
    (∀ a, 0 ≤ a → (ucp e strong a ↔ a = 0)) ∧
    ¬ ∃ d, decision (ucp e strong) d := by
  sorry
end
end OMA.S_mo_236518
