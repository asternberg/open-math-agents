import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Invariant images do not give equivariance for a finite group
Source https://mathoverflow.net/questions/444264
Credit: @asternberg

We use precisely the family condition of the question. Smoothness is
joint and every slice is a smooth embedding, even a closed embedding
admitting a global smooth left inverse. The source manifold is the
horizontal line with trivial action. The ambient involution reflects
in this line. Time is restricted to [0,1] after smooth extension.

The last two conclusions identify the obstruction. There is no
continuous lift of one reflected orbit back through these embeddings.
Such lifts always exist for a compact source and invariant images.
-/
namespace OMA.S_mo_444264
noncomputable section
open Set Topology
open scoped ContDiff
abbrev Plane := ℝ × ℝ
abbrev Time := Icc (0:ℝ) 1

def act (g : ZMod 2) (p : Plane) := if g = 0 then p else (p.1,-p.2)

def F (t x : ℝ) : Plane := (x - t*x^2,t*(1-2*t*x))

theorem main :
    Fintype.card (ZMod 2) = 2 ∧ (∀ p, act 0 p = p) ∧
    (∀ g h p, act (g+h) p = act g (act h p)) ∧
    (∀ g, ContDiff ℝ ∞ (act g)) ∧
    ContDiff ℝ ∞ (fun p : Plane => F p.2 p.1) ∧
    (∀ x, F 0 x = (x,0)) ∧ (∀ g x, act g (F 0 x) = F 0 x) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ContDiff ℝ ∞ (F t) ∧ IsClosedEmbedding (F t) ∧
      (∃ L : Plane → ℝ, ContDiff ℝ ∞ L ∧ Function.LeftInverse L (F t)) ∧
      ∀ g, act g '' range (F t) = range (F t)) ∧
    (∀ t ∈ Ioc (0:ℝ) 1, ¬ ∃ e : ℝ → Plane,
      (∀ g x, act g (e x) = e x) ∧ range e = range (F t)) ∧
    (¬ ∃ a : Time → ℝ, Continuous a ∧ ∀ t : Time, F t (a t) = act 1 (F t 0)) ∧
    (∀ (N M : Type) [TopologicalSpace N] [CompactSpace N]
      [TopologicalSpace M] [T2Space M] (h : N × Time → M) (r : M → M),
        Continuous h → Continuous r → (∀ t, Function.Injective fun x => h (x,t)) →
        (∀ t x, ∃ y, h (y,t) = r (h (x,t))) →
        ∃ a : N × Time → N, Continuous a ∧ ∀ p, h (a p,p.2) = r (h p)) := by
  sorry
end
end OMA.S_mo_444264
