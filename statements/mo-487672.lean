import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# A finite determinant formula in a supersingular Drinfeld family
Source https://mathoverflow.net/questions/487672
Credit: @asternberg

Take the prime (T), which is away from the characteristic since α
is nonzero. A compatible division sequence is written as a formal
power series with its points as coefficients. Multiplication by T
shifts the sequence. The fixed ring of coefficient Frobenius is
the power series ring over the field of q elements.

The formula uses one r by r matrix. For a Frobenius exponent j, retain
the column j mod r and accumulate one linear factor for each block
of length r removed. This works without assuming r and ℓ distinct.
-/
namespace OMA.S_mo_487672
noncomputable section
open PowerSeries Matrix
open scoped Classical
variable {K : Type} [Field K] (σ : K →+* K)
abbrev S (K : Type) [Field K] := PowerSeries K
abbrev Mat (r : ℕ) (K : Type) [Field K] := Matrix (Fin r) (Fin r) (S K)

def tau (j : ℕ) : S K →+* S K := PowerSeries.map (σ^j)
def phi (r : ℕ) (α : K) (x : S K) := C α * x + tau σ r x

def tate (r : ℕ) (α : K) : Set (S K) :=
  {x | (σ^r) (coeff 0 x) + α * coeff 0 x = 0 ∧
    ∀ n, (σ^r) (coeff (n+1) x) + α * coeff (n+1) x = coeff n x}

def fixed (z : S K) : Prop := ∀ n, σ (coeff n z) = coeff n z
def basis {r : ℕ} (α : K) (v : Fin r → S K) : Prop :=
  (∀ j, v j ∈ tate σ r α) ∧
  ∀ x ∈ tate σ r α, ∃! a : Fin r → S K,
    (∀ j, fixed σ (a j)) ∧ ∑ j, v j * a j = x

def represents {r : ℕ} (v : Fin r → S K) (f : S K → S K) (A : Mat r K) : Prop :=
  (∀ i j, fixed σ (A i j)) ∧ ∀ j, f (v j) = ∑ i, v i * A i j

def shift (α : K) (r j : ℕ) (k : Fin r) : S K :=
  if j%r = k.val then ∏ m ∈ Finset.range (j/r), (X - C ((σ^(j%r+r*m)) α)) else 0

def act {n : ℕ} (d : Fin n → ℕ) (b : Fin n → S K) (x : S K) :=
  ∑ l, b l * tau σ (d l) x

def formula {n : ℕ} (α : K) (r : ℕ) (d : Fin n → ℕ) (b : Fin n → S K) : Mat r K :=
  Matrix.of fun i k => ∑ l, tau σ i.val (b l) * shift σ α r (i.val + d l) k

def special (r ℓ : ℕ) (α μ lam : K) (x : S K) :=
  C lam*x + phi σ r α (C μ * tau σ ℓ x) +
    (phi σ r α (phi σ r α (tau σ (2*ℓ) x)) + tau σ (2*ℓ) x)

def additive {n : ℕ} (d : Fin n → ℕ) (a : Fin n → K) (z : K) : K :=
  ∑ j, a j * (σ^(d j)) z

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] (q r : ℕ), 1 < q → 2 ≤ r →
    (q:K)=0 → ∀ (σ : K →+* K), (∀ a, σ a = a^q) → ∀ α : K, α≠0 →
    (∃ v : Fin r → S K, basis σ α v) ∧
    ∀ v : Fin r → S K, basis σ α v →
    (∀ (n : ℕ) (d : Fin n → ℕ) (b : Fin n → S K),
      Set.MapsTo (act σ d b) (tate σ r α) (tate σ r α) →
      (∃! A : Mat r K, represents σ v (act σ d b) A) ∧
      ∀ A, represents σ v (act σ d b) A → A.det = (formula σ α r d b).det) ∧
    (∀ (n : ℕ) (d : Fin n → ℕ) (a : Fin n → K),
      (∀ z, additive σ d a (α*z + (σ^r) z) =
        α * additive σ d a z + (σ^r) (additive σ d a z)) →
      Set.MapsTo (act σ d (fun j => C (a j))) (tate σ r α) (tate σ r α)) ∧
    (∀ (n : ℕ) (d : Fin n → ℕ) (b : Fin n → S K) (a : Fin r → S K),
      (∀ j, fixed σ (a j)) →
      act σ d b (∑ j, v j * a j) = ∑ j, act σ d b (v j) * a j) ∧
    ∀ (ℓ : ℕ) (μ lam : K), (σ^ℓ) α = α → (σ^r) μ = μ → (σ^r) lam = lam →
      (∃! A : Mat r K, represents σ v (special σ r ℓ α μ lam) A) ∧
      ∀ A, represents σ v (special σ r ℓ α μ lam) A →
        A.det = (formula σ α r ![0,ℓ,2*ℓ] ![C lam,X*C μ,X^2+1]).det := by
  sorry
end
end OMA.S_mo_487672
