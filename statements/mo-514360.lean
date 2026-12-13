import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Group
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Framing and equivariance for sheetwise geometric developments

Source https://mathoverflow.net/questions/514360
Credit: @asternberg

We specify a notion of assembly. Use locally constant chart labels on
the disjoint chart domains U with quotient Z. Each oriented seam or
overlap carries a chosen element of the model isometry group extending
the identification. Opposite orientations use inverse elements.

A development aligns these chosen extensions by one frame per chart.
It is allowed to have overlapping images of distinct pages in X. The
statement gives the exact obstruction, constructs the global symmetry
action in these coordinates, and proves uniqueness up to a single
model transformation on a connected graph. One can use this locally
on seam stars. No global injectivity or smoothness across a branch is
part of this notion.
-/

namespace OMA.S_mo_514360
open Topology

variable {I G : Type} [Group G]
inductive Walk (edge : I → I → G → Prop) : I → I → G → Prop
  | empty (i : I) : Walk edge i i 1
  | push {i j k : I} {g h : G} (path : Walk edge i j g) (move : edge j k h) :
      Walk edge i k (h*g)

def fits (edge : I → I → G → Prop) (a : I → G) : Prop :=
  ∀ i j g, edge i j g → a j * g = a i

theorem main :
    ∀ (I G P U Z X : Type) [Group G] [Group P] [TopologicalSpace U] [TopologicalSpace Z]
      [MetricSpace X] [MulAction G X] [IsIsometricSMul G X]
      [MulAction P I] [MulAction P U] [MulAction P Z]
      (q : U → Z) (label : U → I) (chart : U → X)
      (edge : I → I → G → Prop) (base : I) (b : P → I → G),
      IsQuotientMap q → IsLocallyConstant label → Continuous chart →
      (∀ i j g, edge i j g → edge j i g⁻¹) →
      (∀ i, ∃ g, Walk edge base i g) →
      (∀ u v, q u = q v → ∃ g, Walk edge (label u) (label v) g ∧ chart v = g • chart u) →
      (∀ (p : P) (u : U), q (p • u) = p • q u) → (∀ (p : P) (u : U), label (p • u) = p • label u) →
      (∀ (p : P) (u : U), chart (p • u) = b p (label u) • chart u) →
      ((∀ g, Walk edge base base g → g = 1) ∧
        (∀ p r i, b (p*r) i = b p (r • i) * b r i) ∧
        (∀ (p : P) i j g, edge i j g → ∀ h, Walk edge (p • i) (p • j) h →
          h * b p i = b p j * g) ↔
      ∃ (a : I → G) (ρ : P →* G) (D : Z → X),
        fits edge a ∧ (∀ (p : P) i, a (p • i) * b p i = ρ p * a i) ∧
        Continuous D ∧ (∀ u, D (q u) = a (label u) • chart u) ∧
        (∀ (p : P) z, D (p • z) = ρ p • D z) ∧
        (∀ u v, label u = label v → dist (D (q u)) (D (q v)) = dist (chart u) (chart v)) ∧
        (∀ a' : I → G, fits edge a' → ∃! c : G, ∀ i, a' i = c * a i)) := by
  sorry
end OMA.S_mo_514360
