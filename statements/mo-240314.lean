import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact search width for structured factoring
Source https://mathoverflow.net/questions/240314
Credit: @asternberg

Write t = floor(sqrt a) and work in the box [0,s t]^2. For bounded
s these are the sizes in the question. Put g = gcd(a,b,c). We derive
at most 4sg+3 lines, with at most two possibilities per line, using
one truncated Euclidean computation. This does not assume coprimality.
For the worst case the size promise includes ordinary balanced products.
-/
namespace OMA.S_mo_240314

/-- Extended Euclidean descent. u and v track the signed coefficients
of b paired with the remainders x and y multiplying c. -/
inductive Walk (t : ℤ) : ℤ → ℤ → ℤ → ℤ → ℕ → ℤ → ℤ → Prop
  | stop (x y u v : ℤ) (h : y ≤ t) : Walk t x y u v 0 v y
  | more (x y u v : ℤ) (n : ℕ) (p q : ℤ) (h : t < y)
      (next : Walk t y (x % y) v (u - (x / y) * v) n p q) :
      Walk t x y u v (n+1) p q

def built (a b c t p q : ℤ) : Prop :=
  let d : ℤ := a.gcd c
  let x := a / d
  if x ≤ t then p = 0 ∧ q = x
  else ∃ n : ℕ, Walk t x ((b * a.gcdB c) % x) 0 d n p q ∧
        3^n ≤ (2*x) * 2^n

def sol (a b c M t s x y : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ s*t ∧ 0 ≤ y ∧ y ≤ s*t ∧ (a*x+b)*(a*y+c)=M

def rem (a b c M p q : ℤ) : ℤ :=
  let d : ℤ := a.gcd c
  (((M-b*c)/a)*(p * (a.gcdB c * d.gcdA b) + q * d.gcdB b)) % a

open Polynomial in
noncomputable def bilinear (a b c d : ℤ) : ℤ[X][X] :=
  C (C a * X + C c) * X + C (C b * X + C d)

theorem main :
    (∀ a b c M t s : ℤ, 0 < a → 0 < b → 0 < c → 0 < M → 0 < t → 0 < s →
      t^2 ≤ a → a < (t+1)^2 →
      let g : ℤ := (a.gcd c : ℤ).gcd b
      ∃ p q : ℤ, built a b c t p q ∧ (p ≠ 0 ∨ q ≠ 0) ∧ |p| ≤ t ∧ |q| ≤ t ∧
        (∀ x y, sol a b c M t s x y → ∃ j : ℤ, |j| ≤ 2*s*g+1 ∧
          g*(p*x+q*y) = rem a b c M p q + j*a) ∧
        (∀ x y X Y, sol a b c M t s x y → sol a b c M t s X Y →
          p*x+q*y = p*X+q*Y → x = X ∧ y = Y ∨ p*(a*x+b)*(a*X+b)=q*M) ∧
        ∀ x y X Y z w, sol a b c M t s x y → sol a b c M t s X Y →
          sol a b c M t s z w → p*x+q*y = p*X+q*Y → p*x+q*y = p*z+q*w →
          (x,y) = (X,Y) ∨ (x,y) = (z,w) ∨ (X,Y) = (z,w)) ∧
    (∀ a b c M N : ℤ, 0 < a → 0 < M → 0 < N → (∃ x y : ℤ, (a*x+b)*(a*y+c)=M) →
      let g : ℤ := (a.gcd c : ℤ).gcd b
      ∃ A B C D : ℤ, a = g*A ∧ c = g*B ∧ b = g*C ∧
        (∃ u v w : ℤ, u*A+v*B+w*C = 1) ∧ A*D ≠ B*C ∧ Irreducible (bilinear A B C D) ∧
        (∀ x y, (a*x+b)*(a*y+c)=M ↔ A*x*y+B*x+C*y+D=0) ∧
        (g*N ≤ a → (N*N)^3 ≤ (A*N*N)^2)) ∧
    (∀ t N x y : ℤ, 0 < t →
      (sol (t^2) (t^3) (t^3) (t^4*N) t 3 x y ∧ t ≤ x ∧ t ≤ y ↔
        2*t ≤ x+t ∧ x+t ≤ 4*t ∧ 2*t ≤ y+t ∧ y+t ≤ 4*t ∧ (x+t)*(y+t)=N)) := by
  sorry
end OMA.S_mo_240314
