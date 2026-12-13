import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-!
# A finite interpolation test for smooth realizations of synthetic planes
Source https://mathoverflow.net/questions/408708
Credit: @asternberg

The input is only points P and subsets called lines. No continuity of
joining or intersecting lines and no topology on a set of lines is
postulated. The criterion works for arbitrary incidence families.

Use labels for injections from Euclidean space, some adapted to lines.
Use a countable subcover, allowing additional labels for straightening
individual lines. A line is an embedded submanifold in the usual slice
chart sense. For transverse lines at an isolated intersection one can
also ask for simultaneous complementary slices.

On each overlap the consistency test reads the change of parameters
only on a countable dense sample. In particular there is no assumption
that the bijections on overlaps are continuous. Tensor entries are new
variables in every finite test.
-/
namespace OMA.S_mo_408708
noncomputable section
open Set Topology Filter TopologicalSpace
open scoped ContDiff
structure Space where
  V : Type
  [normed : NormedAddCommGroup V]
  [ns : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
instance normed (B : Space) : NormedAddCommGroup B.V := B.normed
instance ns (B : Space) : NormedSpace ℝ B.V := B.ns
instance fd (B : Space) : FiniteDimensional ℝ B.V := B.fd


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
def fibre (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ℕ → Space
  | 0 => ⟨E⟩
  | j+1 => ⟨E →L[ℝ] (fibre E j).V⟩
abbrev Jet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) := (fibre E j).V
abbrev Table (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] := ∀ j, E → Jet E j
def app {j : ℕ} (a : Jet E (j+1)) (v : E) :=
  (show E →L[ℝ] Jet E j from a) v
inductive Task (E : Type)
  | pin (x : E)
  | bound (j : ℕ) (x y : E) (ε : ℝ)
def read (W S : Set E) (f : E → E) (r : ℕ → E → ℝ → ℝ) (a : Table E) :
    Task E → Prop
  | .pin x => x ∈ S → a 0 x = f x
  | .bound j x y ε => x ∈ W → y ∈ W → 0 < ε → dist y x < r j x ε →
      ‖a j y - a j x - app (a (j+1) x) (y-x)‖ ≤ ε * ‖y-x‖
def test (W : Set E) (f : E → E) : Prop :=
  ∃ (S : Set E) (B : ℕ → E → ℝ) (r : ℕ → E → ℝ → ℝ),
    S.Countable ∧ S ⊆ W ∧ W ⊆ closure S ∧ (∀ j x ε, 0 < r j x ε) ∧
    ∀ F : Finset (Task E), ∃ a : Table E, (∀ j x, ‖a j x‖ ≤ B j x) ∧
      ∀ q ∈ F, read W S f r a q

variable {P I : Type}
def overlap (e : I → E → P) (i j : I) := e i ⁻¹' range (e j)
def basic (e : I → E → P) (d : I → P → E) (L : Set (Set P)) (tr : Bool) : Prop :=
  (∀ i, Function.LeftInverse (d i) (e i)) ∧
  (∃ c : Set I, c.Countable ∧ ∀ x, ∃ i ∈ c, x ∈ range (e i)) ∧
  (∀ l ∈ L, ∃ H : Submodule ℝ E, ∀ x ∈ l, ∃ i, x ∈ range (e i) ∧ e i ⁻¹' l = (H : Set E)) ∧
  (tr = true → ∀ l ∈ L, ∀ m ∈ L, l ≠ m → ∀ x ∈ l ∩ m,
    ∃ i, x ∈ range (e i) ∧ ∃ H K : Submodule ℝ E, IsCompl H K ∧
      e i ⁻¹' l = (H : Set E) ∧ e i ⁻¹' m = (K : Set E))

def gluedOpen (e : I → E → P) (s : Set P) : Prop := ∀ i, IsOpen (e i ⁻¹' s)

def raw (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Set (Set P)) (tr conn : Bool) : Prop :=
  ∃ (I : Type) (e : I → E → P) (d : I → P → E), basic e d L tr ∧
    (conn = true → ∀ s t : Set P, gluedOpen e s → gluedOpen e t → univ ⊆ s ∪ t →
      s.Nonempty → t.Nonempty → (s ∩ t).Nonempty) ∧
    ∀ i j, IsOpen (overlap e i j) ∧ IsClosed {z : E × E | e i z.1 = e j z.2} ∧
      test (overlap e i j) (d j ∘ e i)

def realization (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Set (Set P)) (tr conn : Bool) : Prop :=
  ∃ (_ : TopologicalSpace P) (I : Type) (e : I → E → P) (d : I → P → E),
    T2Space P ∧ SecondCountableTopology P ∧ (conn = true → IsPreconnected (univ : Set P)) ∧
    basic e d L tr ∧ (∀ i, IsOpenEmbedding (e i)) ∧
    ∀ i j, ContDiffOn ℝ ∞ (d j ∘ e i) (overlap e i j)

theorem main : ∀ (P E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Set (Set P)) (tr conn : Bool),
    realization E L tr conn ↔ raw E L tr conn := by
  sorry
end
end OMA.S_mo_408708
