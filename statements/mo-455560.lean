import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A distortion test and joint multifractal bounds for welded Jordan curves

Source: https://mathoverflow.net/questions/455560
Credit: @asternberg

The question asks what the welding homeomorphism h tells us about the
resulting loop, specifically asking for multifractal consequences. We
give conditions on h alone with conclusions for every realization.

Use the circle of circumference one and the convention g = f ∘ h,
with f the interior and g the exterior boundary parametrization.
The two measures are the images of normalized angular length. For a
conformal welding these are harmonic measures at the images of zero and
infinity, respectively. All balls below are ordinary Euclidean disks,
even when they meet the loop in many components. The argument actually
works for arbitrary homeomorphic boundary parametrizations.

The first assertion recovers the angular distortion inequalities with
their exact constants from finite disjoint packs of arbitrarily small
disks. The second is an endpoint Hausdorff measure estimate for
simultaneous, possibly sporadic, power contrasts. The third bounds the
usual joint local dimension spectrum under a weaker power bound on the
angular errors. The last treats singular weldings separately.
-/

namespace OMA.S_mo_455560

open MeasureTheory Metric
open scoped ENNReal

abbrev Angle := AddCircle (1 : ℝ)
abbrev Chart (Γ : Set ℂ) := Angle ≃ₜ Γ

noncomputable def side {Γ : Set ℂ} (f : Chart Γ) : Measure ℂ :=
  (volume : Measure Angle).map (fun x => (f x).val)

/-- An angular test involving only h and two nonnegative constants. -/
def Angular (h : Angle ≃ₜ Angle) (t K : ℝ) : Prop :=
  ∀ A : Set Angle, MeasurableSet A →
    volume.real (h '' A) ≤ t * volume.real A + K

/-- The corresponding inequality on finite disjoint families of disks. -/
def DiskTest (Γ : Set ℂ) (μ ν : Measure ℂ) (t K δ : ℝ) : Prop :=
  ∀ (P : Finset ℂ) (r : ℂ → ℝ),
    (∀ z ∈ P, z ∈ Γ ∧ 0 < r z ∧ r z < δ) →
    (P : Set ℂ).PairwiseDisjoint (fun z => closedBall z (r z)) →
    (∑ z ∈ P, μ.real (closedBall z (r z))) ≤
      t * (∑ z ∈ P, ν.real (closedBall z (r z))) + K

/-- Both inequalities must hold at the same arbitrarily small radii. -/
def Contrast (Γ : Set ℂ) (μ ν : Measure ℂ) (a b : ℝ) : Set ℂ :=
  {z | z ∈ Γ ∧ ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧
    r ^ a ≤ μ.real (closedBall z r) ∧ ν.real (closedBall z r) ≤ r ^ b}

/-- Local dimension a, expressed by its two power bounds with arbitrary slack. -/
def LocalDim (μ : Measure ℂ) (z : ℂ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    r ^ (a + ε) ≤ μ.real (closedBall z r) ∧ μ.real (closedBall z r) ≤ r ^ (a - ε)

def Joint (Γ : Set ℂ) (μ ν : Measure ℂ) (a b : ℝ) : Set ℂ :=
  {z | z ∈ Γ ∧ LocalDim μ z a ∧ LocalDim ν z b}

/-- Mass at least r^s along some sequence of radii tending to zero. -/
def Thick (μ : Measure ℂ) (s : ℝ) : Set ℂ :=
  {z | ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧ r ^ s ≤ μ.real (closedBall z r)}

theorem main :
    ∀ (Γ : Set ℂ) (f g : Chart Γ) (h : Angle ≃ₜ Angle),
      (∀ x, g x = f (h x)) →
      (∀ t K δ : ℝ, 0 ≤ t → 0 ≤ K → 0 < δ →
        (Angular h t K ↔ DiskTest Γ (side f) (side g) t K δ)) ∧
      (∀ (p : ℝ) (D : ℕ → ℝ), 0 ≤ p → (∀ n, 0 ≤ D n) →
        (∀ n : ℕ, Angular h (2 ^ n) (D n)) →
        Summable (fun n : ℕ => ((2 : ℝ) ^ n) ^ p * D n) →
        ∀ a b s : ℝ, 0 ≤ a → a < b → 0 ≤ s → a - p * (b - a) ≤ s →
          μH[s] (Contrast Γ (side f) (side g) a b) = 0) ∧
      (∀ p C : ℝ, 0 < p → 0 ≤ C →
        (∀ n : ℕ, Angular h (2 ^ n) (C * ((2 : ℝ) ^ n) ^ (-p))) →
        ∀ a b : ℝ, 0 ≤ a → a < b →
          (dimH (Joint Γ (side f) (side g) a b) ≤ ENNReal.ofReal (a - p * (b - a))) ∧
          (a - p * (b - a) < 0 → Joint Γ (side f) (side g) a b = ∅)) ∧
      ((∃ A : Set Angle, MeasurableSet A ∧ volume Aᶜ = 0 ∧ volume (h '' A) = 0) →
        ∀ s : ℝ, 0 ≤ s → μH[s] (Γ ∩ Thick (side f) s ∩ Thick (side g) s) = 0) := by
  sorry

end OMA.S_mo_455560
