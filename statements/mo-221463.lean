import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-!
# Finite obstruction tests for embeddings into both real Grassmannians
Source https://mathoverflow.net/questions/221463
Credit: @asternberg

Use the standard matrix model. A k-plane is its symmetric projection
of trace k. For the affine Grassmannian also record the unique point
of the plane perpendicular to the direction space. These are closed
equations even in the noncompact affine case.

X carries any compatible metric. For smooth embeddings take c to be
the inverse charts of a smooth atlas, with parameter domains the whole
model space E (one can reparametrize open balls). An empty chart list
gives the purely topological version. No compactness of X is required.

Fix positive bounds and radii before choosing finite lists of requests.
A sample is just a table of vectors. Each finite list reads finitely
many entries. The unused entries can all be zero. No continuity,
coherence across samples, or derivative property is imposed on a table.
-/
namespace OMA.S_mo_221463
noncomputable section
open Set Topology Filter
open scoped ContDiff
abbrev Y (n : ℕ) := (Fin n → Fin n → ℝ) × (Fin n → ℝ)
def plane {n : ℕ} (k : ℕ) (aff : Bool) (y : Y n) : Prop :=
  (∀ i j, y.1 i j = y.1 j i) ∧
  (∀ i j, ∑ l, y.1 i l * y.1 l j = y.1 i j) ∧
  (∑ i, y.1 i i) = (k:ℝ) ∧
  (∀ i, ∑ j, y.1 i j * y.2 j = 0) ∧ (aff = false → y.2 = 0)

structure Space where
  V : Type
  [normed : NormedAddCommGroup V]
  [ns : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
instance normed (B : Space) : NormedAddCommGroup B.V := B.normed
instance ns (B : Space) : NormedSpace ℝ B.V := B.ns
instance fd (B : Space) : FiniteDimensional ℝ B.V := B.fd

variable {X I E : Type} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {n k : ℕ}
def jetSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) : ℕ → Space
  | 0 => ⟨Y n⟩
  | j+1 => ⟨E →L[ℝ] (jetSpace E n j).V⟩

abbrev J (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n j : ℕ) := (jetSpace E n j).V
abbrev Table (X I E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n : ℕ) :=
  (X → Y n) × (∀ j, I → E → J E n j)

structure Bounds (X I E : Type) where
  radius : X → ℝ → ℝ
  scale : I → ℕ → E → ℝ → ℝ
  lower : I → E → E → ℝ
  size : X → ℝ
  sizeJ : ℕ → I → E → ℝ

def positive (b : Bounds X I E) : Prop :=
  (∀ x ε, 0 < ε → 0 < b.radius x ε) ∧
  (∀ i j x ε, 0 < ε → 0 < b.scale i j x ε) ∧
  (∀ i x v, v ≠ 0 → 0 < b.lower i x v)

def box (b : Bounds X I E) (n : ℕ) : Set (Table X I E n) :=
  (univ.pi fun x => Metric.closedBall 0 (b.size x)) ×ˢ
    (univ.pi fun j => univ.pi fun i => univ.pi fun x => Metric.closedBall 0 (b.sizeJ j i x))

inductive Request (X I E : Type)
  | target (x : X)
  | near (x y : X) (ε : ℝ)
  | far (x y : X) (ε : ℝ)
  | base (i : I) (x : E)
  | slope (i : I) (x v : E)
  | remainder (i : I) (j : ℕ) (x y : E) (ε : ℝ)

def applyJ {j : ℕ} (a : J E n (j+1)) (v : E) :=
  (show E →L[ℝ] J E n j from a) v

def check (c : I → E → X) (b : Bounds X I E) (k : ℕ) (aff : Bool)
    (a : Table X I E n) : Request X I E → Prop
  | .target x => plane k aff (a.1 x)
  | .near x y ε => 0 < ε → dist y x < b.radius x ε → dist (a.1 y) (a.1 x) ≤ ε
  | .far x y ε => 0 < ε → ε ≤ dist y x → b.radius x ε ≤ dist (a.1 y) (a.1 x)
  | .base i x => a.2 0 i x = a.1 (c i x)
  | .slope i x v => v ≠ 0 → b.lower i x v ≤ ‖applyJ (a.2 1 i x) v‖
  | .remainder i j x y ε => 0 < ε → dist y x < b.scale i j x ε →
      ‖a.2 j i y - a.2 j i x - applyJ (a.2 (j+1) i x) (y-x)‖ ≤ ε*‖y-x‖

def feasible (c : I → E → X) (n k : ℕ) (aff : Bool) : Prop :=
  ∃ b : Bounds X I E, positive b ∧ ∀ S : Finset (Request X I E),
    ∃ a ∈ box b n, ∀ r ∈ S, check c b k aff a r

def embeds (c : I → E → X) (n k : ℕ) (aff : Bool) : Prop :=
  ∃ f : X → Y n, IsEmbedding f ∧ (∀ x, plane k aff (f x)) ∧
    ∀ i, ContDiff ℝ ∞ (f ∘ c i) ∧ ∀ x, Function.Injective (fderiv ℝ (f ∘ c i) x)

theorem main : ∀ (X I E : Type) [MetricSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (c : I → E → X) (n k : ℕ) (aff : Bool),
    embeds c n k aff ↔ feasible c n k aff := by
  sorry
end
end OMA.S_mo_221463
