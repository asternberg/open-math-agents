import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# A neighborhood homotopy signature for recognizing compact CW spaces
Source https://mathoverflow.net/questions/371836
Credit: @asternberg

Compare X to any compact Hausdorff CW complex Y and existentially
quantify Y for the recognition criterion. No bound on dimension is
needed. Use indexed systems of nonempty connected open neighborhoods.
The only comparison of their homotopy types is one bit per pair,
whether the union is connected. A union is itself an open neighborhood
of a one- or two-point subspace. Connectedness is homotopy invariant.

Use common index lists for finite covers separating pairs at fine
scales. The underlying sets, points and inclusion maps are not matched.
The criterion is global and uses a system of neighborhoods rather than
just individual local homotopy groups.
-/
namespace OMA.S_mo_371836
open Topology Set
variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]

def system (U : I → Set X) (levels : Set (Finset I)) : Prop :=
  (∀ i, IsOpen (U i) ∧ IsConnected (U i)) ∧
  (∀ x : X, ∀ O : Set X, x ∈ O → IsOpen O → ∃ i, x ∈ U i ∧ U i ⊆ O) ∧
  (∀ s ∈ levels, ∀ x : X, ∃ i ∈ s, x ∈ U i) ∧
  ∀ x y : X, x ≠ y → ∃ s ∈ levels, ∀ i ∈ s, x ∈ closure (U i) → y ∉ closure (U i)

def signatureMatch (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ (I : Type) (U : I → Set X) (V : I → Set Y) (levels : Set (Finset I)),
    system U levels ∧ system V levels ∧
    ∀ i j, IsPreconnected (U i ∪ U j) ↔ IsPreconnected (V i ∪ V j)

theorem main : ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    [CWComplex (univ : Set Y)], Nonempty (X ≃ₜ Y) ↔ signatureMatch X Y := by
  sorry
end OMA.S_mo_371836
