import Mathlib.Topology.Bases
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Set.Countable
/-!
# One two-step graph move for all topological manifolds
Source https://mathoverflow.net/questions/374489
Credit: @asternberg

Present a space by countably many nonempty relatively compact opens,
rich enough to interpolate compact sets inside open sets. Record only
the directed graph of compact containment, allowing loops. Two graphs
are related by one move if they are the respective two-step relations
on the two shores of a directed bipartite graph. In Boolean matrix
language these are RS and SR. This is a global countable move.
-/
namespace OMA.S_mo_374489
open Set TopologicalSpace
variable {X I : Type} [TopologicalSpace X]
def charts (U : I → Set X) : Prop :=
  (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ IsCompact (closure (U i))) ∧
  ∀ K O : Set X, K.Nonempty → IsCompact K → IsOpen O → K ⊆ O →
    ∃ i, K ⊆ U i ∧ closure (U i) ⊆ O
def graph (U : I → Set X) (i j : I) : Prop := closure (U i) ⊆ U j

def move {I J : Type} (A : I → I → Prop) (B : J → J → Prop) : Prop :=
  ∃ R : I → J → Prop, ∃ S : J → I → Prop,
    (∀ i k, A i k ↔ ∃ j, R i j ∧ S j k) ∧
    (∀ j l, B j l ↔ ∃ i, S j i ∧ R i l)

theorem main :
    (∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [SecondCountableTopology X], ∃ (I : Type), Countable I ∧ ∃ U : I → Set X, charts U) ∧
    (∀ (X Y I J : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
      (U : I → Set X) (V : J → Set Y), charts U → charts V →
      (Nonempty (X ≃ₜ Y) ↔ move (graph U) (graph V))) := by
  sorry
end OMA.S_mo_374489
