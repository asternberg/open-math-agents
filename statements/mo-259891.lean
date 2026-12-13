import Mathlib.Topology.Bases
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Set.Countable
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Covering.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity

/-!
# A Boolean square-root criterion for free involutions
Source https://mathoverflow.net/questions/259891
Credit: @asternberg

All topological manifolds, with no restriction to closed ones.
Record the compact containment graph on a countable precompact basis
closed under nonempty finite unions, and the finite covering relation.
An arbitrary Boolean square root, with no presumed continuity or
symmetry, suffices if its safe vertices cover each compact patch.
Safety uses only the graph and the square root.

The last clause treats the homotopy question as asked. The witnesses
are the cylinder and the open Möbius band. Both are ordinary surfaces
without boundary and neither is compact. See also the earlier Möbius
band obstruction at https://math.stackexchange.com/questions/4039584 .
-/
namespace OMA.S_mo_259891
noncomputable section
open Set TopologicalSpace
open scoped ComplexConjugate
variable {X I : Type} [TopologicalSpace X]
def charts (U : I → Set X) : Prop :=
  (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ IsCompact (closure (U i))) ∧
  ∀ K O : Set X, K.Nonempty → IsCompact K → IsOpen O → K ⊆ O →
    ∃ i, K ⊆ U i ∧ closure (U i) ⊆ O
def graph (U : I → Set X) (i j : I) : Prop := closure (U i) ⊆ U j

def free (X : Type) [TopologicalSpace X] : Prop :=
  ∃ f : X → X, Continuous f ∧ Function.Involutive f ∧ ∀ x, f x ≠ x

def covers (U : I → Set X) (a : I) (t : Finset I) : Prop :=
  closure (U a) ⊆ ⋃ i ∈ t, U i
def root (A : I → I → Prop) (C : I → Finset I → Prop) : Prop :=
  ∃ R : I → I → Prop, (∀ i k, A i k ↔ ∃ j, R i j ∧ R j k) ∧
    ∀ a, ∃ t, C a t ∧ ∀ i ∈ t, ¬ ∃ k l, A k i ∧ A k l ∧ R l i

def deck (b : Bool) (n : ℤ) (z : ℂ) : ℂ :=
  (if b = true ∧ n % 2 = 1 then conj z else z) + n
def model (b : Bool) (M : Type) [TopologicalSpace M] : Prop :=
  ∃ p : ℂ → M, IsCoveringMap p ∧ Function.Surjective p ∧
    ∀ z w, p z = p w ↔ ∃ n, z = deck b n w

theorem main :
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [SecondCountableTopology X], ∃ (I : Type), Countable I ∧ ∃ U : I → Set X, charts U) ∧
    (∀ (X I : Type) [TopologicalSpace X] [T2Space X] (U : I → Set X), charts U →
      (free X ↔ root (graph U) (covers U))) ∧
    (∃ (C M : Type) (_ : TopologicalSpace C) (_ : TopologicalSpace M),
      model false C ∧ model true M ∧ Nonempty (ContinuousMap.HomotopyEquiv C M) ∧
        free C ∧ ¬ free M) := by
  sorry
end
end OMA.S_mo_259891
