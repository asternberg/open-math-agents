import Mathlib.RingTheory.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.LinearCombination

/-!
# An ideal test for the additive coadjoint orbit problem

Source https://mathoverflow.net/questions/230624
Credit: @asternberg

For the orthogonal or symplectic group take its nonsingular symmetric
or alternating form B. Set special to true to require determinant one.
Use the actual Lie algebra dual. In coordinates one can extend each
functional to all matrices by linear algebra. The test works with
any such extensions and any basis of the Lie algebra.

The unknowns are the entries of one matrix per orbit. All equations
other than the optional determinant tests are quadratic or lower.
The sole ideal membership test works over any algebraically closed
field of characteristic zero and includes nonclosed orbits.
-/
namespace OMA.S_mo_230624
noncomputable section
open Matrix MvPolynomial Module
open scoped Classical

abbrev M (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
abbrev Vars (m r : ℕ) := Fin m × Fin r × Fin r
abbrev P (m r : ℕ) (K : Type) [CommSemiring K] := MvPolynomial (Vars m r) K
variable {K : Type} [Field K] {r m : ℕ}

def lie (B : M r K) : Submodule K (M r K) where
  carrier := {X | Xᵀ*B + B*X = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hx hy
    change Xᵀ*B + B*X = 0 at hx
    change Yᵀ*B + B*Y = 0 at hy
    simp only [Set.mem_ofPred_eq,transpose_add,add_mul,mul_add]
    rw [add_add_add_comm,hx,hy,zero_add]
  smul_mem' := by
    intro t X hx
    change Xᵀ*B + B*X = 0 at hx
    simp [← smul_add,hx]

def solves (B : M r K) (special : Bool) (f : Fin m → Dual K (lie B)) : Prop :=
  ∃ g h : Fin m → M r K,
    (∀ i, g i * h i = 1 ∧ h i * g i = 1 ∧ (g i)ᵀ * B * g i = B ∧
      (special = true → (g i).det = 1)) ∧
    ∀ Y : lie B, ∃ Z : Fin m → lie B, (∀ i, (Z i).val = h i * Y.val * g i) ∧
      ∑ i, f i (Z i) = 0

def symb (i : Fin m) : M r (P m r K) := of fun j k => X (i,j,k)

def embed (m : ℕ) (A : M r K) : M r (P m r K) := A.map C

def pairing (a : Dual K (M r K)) (U : M r (P m r K)) : P m r K :=
  ∑ j, ∑ k, C (a (single j k 1)) * U j k

def equations (B : M r K) (special : Bool) (a : Fin m → Dual K (M r K))
    {d : ℕ} (e : Basis (Fin d) K (lie B)) : Set (P m r K) :=
  let g := symb (K:=K) (r:=r) (m:=m)
  let h := fun i => embed m B⁻¹ * (g i)ᵀ * embed m B
  Set.range (fun t : Vars m r =>
    ((g t.1)ᵀ * embed m B * g t.1 - embed m B) t.2.1 t.2.2) ∪
  Set.range (fun i => if special then (g i).det - 1 else 0) ∪
  Set.range (fun j => ∑ i, pairing (a i) (h i * embed m (e j).val * g i))

theorem main : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (m r : ℕ)
    (B : M r K), IsUnit B.det → ∀ (special : Bool) (f : Fin m → Dual K (lie B)),
    (∃ a : Fin m → Dual K (M r K), ∀ i, (a i).comp (lie B).subtype = f i) ∧
    ∀ (a : Fin m → Dual K (M r K)), (∀ i, (a i).comp (lie B).subtype = f i) →
      ∀ (d : ℕ) (e : Basis (Fin d) K (lie B)),
        (equations B special a e).Finite ∧
        (solves B special f ↔ (1 : P m r K) ∉ Ideal.span (equations B special a e)) := by
  sorry
end
end OMA.S_mo_230624
