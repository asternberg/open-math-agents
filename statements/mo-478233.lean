import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
# Tailoring a downhill road to a noncircular wheel

Source: https://mathoverflow.net/questions/478233 (Max Lonysa Muller)
Credit: @asternberg

The question asks for shapes and their roads without prescribing a dynamical
definition of chaos. Use the no-slip Newton model confirmed in the comments with
as much static friction as needed. We give a class of radial profiles including
an ellipse of axis ratio √2. The whole motion is specified by a single increasing
clock given by quadrature. We also give a polynomial bound on the
separation in angle caused by changing the initial kinetic energy.

Use orthonormal axes along and perpendicular to the descent line, mass one,
gravity (a,−b), central moment I, initial kinetic energy E. Measure the material
angle from the downward radius towards the positive first axis. The rotation
is clockwise by t. The centre is (S(t),0) and the road is (S(t),−r(t)).
At contact the material radius is (0,−r(t)), so S'=r is exactly no slip.
-/

namespace OMA.S_mo_478233

noncomputable section

def Profile (r : ℝ → ℝ) : Prop :=
  Function.Periodic r Real.pi ∧ Differentiable ℝ r ∧
    ∀ t, 1 ≤ r t ∧ r t ≤ 3/2 ∧ |deriv r t| ≤ 1/2

def ellipse (t : ℝ) := Real.sqrt (2 / (1 + Real.sin t ^ 2))

/-- Squared distance of road point s from centre t, minus the squared
body radius along this ray. The downward component is strictly positive. -/
def clearance (r S : ℝ → ℝ) (t s : ℝ) :=
  (S s - S t)^2 + r s^2 -
    r (t + Real.arctan ((S s - S t) / r s)) ^ 2

/-- Squared angular velocity fixed by conservation of energy. -/
def speedSq (r S : ℝ → ℝ) (a I E t : ℝ) := 2 * (E + a * S t) / (I + r t ^ 2)

/-- Reaction in the first axis. In the second axis the reaction is b.
The angular acceleration in the rolling direction is u'/2. -/
def reactionX (r u : ℝ → ℝ) (a t : ℝ) :=
  deriv r t * u t + r t * (deriv u t / 2) - a

def clockLaw (u : ℝ → ℝ) (T : ℝ ≃o ℝ) : Prop :=
  T 0 = 0 ∧ ∀ t ≥ 0, HasDerivAt T (1 / Real.sqrt (u t)) t

/-- The wheel material point labelled x at time s. -/
def wheelX (r S θ : ℝ → ℝ) (x s : ℝ) := S (θ s) + r x * Real.sin (x-θ s)
def wheelY (r θ : ℝ → ℝ) (x s : ℝ) := -r x * Real.cos (x-θ s)

def motion (r S : ℝ → ℝ) (a b I E : ℝ) (T : ℝ ≃o ℝ) : Prop :=
  let u := speedSq r S a I E
  let θ := T.symm
  let ω := fun s => Real.sqrt (u (θ s))
  let V := fun s => r (θ s) * ω s
  clockLaw u T ∧ ∀ s ≥ 0,
    let x := θ s
    let F := reactionX r u a x
    0 ≤ x ∧ 0 < ω s ∧ HasDerivAt θ (ω s) s ∧
    HasDerivAt (fun t => S (θ t)) (V s) s ∧ HasDerivAt V (a+F) s ∧
    I * deriv ω s = -r x * F ∧
    wheelX r S θ x s = S x ∧ wheelY r θ x s = -r x ∧
    HasDerivAt (wheelX r S θ x) 0 s ∧ HasDerivAt (wheelY r θ x) 0 s ∧
    0 < deriv r x * F + r x * b ∧ 0 < a * r x + b * deriv r x

/-- The three mechanical inequalities are positive normal reaction,
strictly downhill road and positive forward speed (squared).
All other road points are strictly exterior, for every orientation. -/
theorem main :
    (Profile ellipse ∧ ellipse 0 ≠ ellipse (Real.pi / 2)) ∧
    (∀ t, (ellipse t * Real.sin t)^2 + (ellipse t * Real.cos t)^2/2 = 1) ∧
    ∀ r, Profile r →
      ∃ S : ℝ → ℝ, S 0 = 0 ∧ (∀ t, HasDerivAt S (r t) t) ∧
        (∀ t s, t ≠ s → (S s - S t)^2 / 4 ≤ clearance r S t s ∧
          0 < clearance r S t s) ∧
        ∀ a b I E : ℝ, 0 < a → a ≤ b → b < 2*a → 0 < I → 0 < E →
          ∃ T : ℝ ≃o ℝ, motion r S a b I E T ∧
            ∀ E' : ℝ, E ≤ E' → ∀ T' : ℝ ≃o ℝ, clockLaw (speedSq r S a I E') T' →
            ∀ s ≥ 0, T.symm s ≤ T'.symm s ∧
              E * (T'.symm s - T.symm s) ≤ (E'-E) * s * (1 + (2*E'+3*a)*(1+s)) := by
  sorry

end
end OMA.S_mo_478233
