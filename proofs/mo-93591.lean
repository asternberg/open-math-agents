import OMAStatements.S_mo_93591
import Mathlib.Tactic.FinCases

/-!
# Nonintegral adjoints on a square of elliptic curves

For all characteristics use y² + xy = x³ − x²/4 + x (the middle
coefficient is zero in characteristic two). Doubling has a preimage
at every geometric point, and (0,0) is a nonzero point of order two.
For any nonzero integer c we can therefore arrange that cX has exact
order two. If an integral geometric endomorphism had rationalization
one quarter of the matrix unit E₂₁, clear denominators by such a c and
evaluate at (X,0). The left side vanishes and the right side does not.
This also excludes every adjoint given by an isomorphism to the dual.
-/

namespace OMA.S_mo_93591
noncomputable section
open WeierstrassCurve Polynomial
open scoped Classical

variable {K : Type} [Field K]

lemma discObstruction (K : Type) [Field K] :
    (1+4*(-1/4:K))^2 - 64 ≠ 0 := by
  by_cases h : (2:K) = 0
  · have e4 : (4:K) = 0 := by rw [show (4:K) = 2*2 by norm_num,h,mul_zero]
    have e64 : (64:K) = 0 := by rw [show (64:K) = 2^6 by norm_num,h]; simp
    simp [e4,e64]
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h h
  have h64 : (64:K) ≠ 0 := by rw [show (64:K) = 2^6 by norm_num]; exact pow_ne_zero _ h
  rw [mul_div_cancel₀ _ h4]
  simpa using h64

lemma smooth (K : Type) [Field K] : (curve K).IsElliptic := by
  rw [isElliptic_iff,isUnit_iff_ne_zero]
  convert discObstruction K using 2
  simp [curve,Δ,b₂,b₄,b₆,b₈]
  ring

lemma twoPoint (K : Type) [Field K] :
    ∃ T : (curve K).Point, T ≠ 0 ∧ (2:ℕ) • T = 0 := by
  have := smooth K
  have h : (curve K).Nonsingular 0 0 := Affine.equation_iff_nonsingular.mp
    ((Affine.equation_iff _ _).mpr (by simp [curve]))
  refine ⟨.some 0 0 h,Affine.Point.some_ne_zero h,?_⟩
  rw [two_nsmul]
  exact Affine.Point.add_of_Y_eq rfl (by simp [Affine.negY,curve])

/-- The duplication formula yields a monic quartic even in characteristic two. -/
lemma quartic [IsAlgClosed K] (a u : K) :
    ∃ x : K, (x^2-1)^2 = u*(4*x^3+(1+4*a)*x^2+4*x) := by
  let q := C (-4*u)*X^3 + C (-2-u*(1+4*a))*X^2 + C (-4*u)*X + C (1:K)
  have deg : q.degree < (X^4 : K[X]).degree := by
    rw [degree_X_pow]
    exact degree_cubic_lt
  obtain ⟨x,h⟩ := IsAlgClosed.exists_root (X^4+q)
    (by rw [degree_add_eq_left_of_degree_lt deg,degree_X_pow]; norm_num)
  simp only [IsRoot.def,q,eval_C,eval_X,eval_add,eval_mul,eval_pow] at h
  exact ⟨x,by linear_combination h⟩

lemma ordinate [IsAlgClosed K] (a x : K) :
    ∃ y : K, y^2 + x*y = x^3 + a*x^2 + x := by
  let q := C (1:K)*X^2+C x*X+C (-(x^3 + a*x^2 + x))
  obtain ⟨y,h⟩ := IsAlgClosed.exists_root q (by
    rw [show q.degree = 2 from degree_quadratic one_ne_zero]; norm_num)
  simp only [IsRoot.def,q,eval_C,eval_X,eval_add,eval_mul,eval_pow] at h
  exact ⟨y,by linear_combination h⟩

lemma doubleX (a x y u : K) (ne : (1+4*a)^2 - 64 ≠ 0)
    (e : y^2+x*y = x^3+a*x^2+x) (f : (x^2-1)^2 = u*(4*x^3+(1+4*a)*x^2+4*x)) :
    y ≠ -y-x-0 ∧
    let l := (3*x^2+2*a*x+1-y) / (y-(-y-x-0))
    l^2+l-a-x-x = u := by
  have eD : (y-(-y-x-0))^2 = 4*x^3+(1+4*a)*x^2+4*x := by linear_combination 4*e
  have nz : y-(-y-x-0) ≠ 0 := by
    intro h
    rw [← eD,h,zero_pow (by decide : 2 ≠ 0),mul_zero,sq_eq_zero_iff,sub_eq_zero] at f
    have eq : 1+4*a = -(8*x) := by
      rw [h,zero_pow (by decide : 2 ≠ 0)] at eD
      linear_combination -eD -(4*x+1+4*a)*f
    apply ne
    rw [eq,neg_sq,mul_pow,f]; ring
  refine ⟨sub_ne_zero.mp nz,?_⟩
  dsimp
  field_simp
  linear_combination f + (-(1+4*a+8*x+4*u))*e

lemma halves (K : Type) [Field K] [IsAlgClosed K] (P : (curve K).Point) :
    ∃ Q : (curve K).Point, (2:ℕ) • Q = P := by
  have := smooth K
  cases P with
  | zero => exact ⟨0,smul_zero _⟩
  | some u v h =>
    obtain ⟨x,hx⟩ := quartic (-1/4) u
    obtain ⟨y,hy⟩ := ordinate (-1/4) x
    have g : (curve K).Nonsingular x y := Affine.equation_iff_nonsingular.mp <|
      (Affine.equation_iff _ _).mpr (by simpa [curve] using hy)
    obtain ⟨nz,e⟩ := doubleX _ _ _ _ (discObstruction K) hy hx
    have hne : y ≠ (curve K).negY x y := by simpa [curve,Affine.negY] using nz
    let Q : (curve K).Point := .some _ _ g
    have he : (2:ℕ) • Q = .some u v h ∨ (2:ℕ) • Q = - .some u v h := by
      unfold Q
      rw [two_nsmul,Affine.Point.add_self_of_Y_ne hne,← Affine.Point.X_eq_iff]
      rw [Affine.addX,Affine.slope_of_Y_ne rfl hne]
      simpa [curve,Affine.negY] using e
    rcases he with he|he
    · exact ⟨Q,he⟩
    · exact ⟨-Q,by rw [smul_neg,he,neg_neg]⟩
end
end OMA.S_mo_93591

namespace OMA.S_mo_93591
noncomputable section
open Matrix
open scoped Classical TensorProduct

lemma incApply (A : M ℤ) (i j) : inc A i j = (A i j:ℚ) := by
  change (algebraMap ℤ ℚ) (A i j) = _
  simp

lemma integerEmbed : Function.Injective inc := by
  intro A B e
  ext i j
  have h := congrArg (fun T : M ℚ => T i j) e
  simp only [incApply] at h
  exact_mod_cast h

lemma finiteOrder : Module.Finite ℤ inc.range := by
  apply Module.Finite.of_surjective inc.rangeRestrict.toLinearMap
  intro x
  obtain ⟨A,hA⟩ := x.property
  exact ⟨A,Subtype.ext hA⟩

lemma unitEntry (i j : Fin 2) : (single i j (1:ℚ)) ∈ inc.range := by
  refine ⟨single i j 1,?_⟩
  change ((single i j 1 : M ℤ).map (algebraMap ℤ ℚ)) = _
  rw [map_single,map_one]

lemma fullSpan : Submodule.span ℚ (inc.range : Set (M ℚ)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [matrix_eq_sum_single x]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  simpa [smul_single] using (Submodule.span ℚ (inc.range : Set (M ℚ))).smul_mem
    (x i j) (Submodule.subset_span (unitEntry i j))

/-- Multiplying by matrix units isolates a scalar from each entry.
A larger order would have to contain a nonintegral rational scalar. -/
lemma maximal (O : Subalgebra ℤ (M ℚ)) [Module.Finite ℤ O] (h : inc.range ≤ O) :
    O = inc.range := by
  refine le_antisymm ?_ h
  intro A ha
  have all (i j : Fin 2) : ∃ z : ℤ, (z:ℚ) = A i j := by
    have one (k : Fin 2) : single k k (A i j) ∈ O := by
      have e := O.mul_mem (O.mul_mem (h (unitEntry k i)) ha) (h (unitEntry j k))
      simpa only [single_mul_mul_single,one_mul,mul_one] using e
    have here : algebraMap ℚ (M ℚ) (A i j) ∈ O := by
      rw [Matrix.algebraMap_eq_diagonal,← sum_single_eq_diagonal]
      exact O.sum_mem (fun k _ => one k)
    have hi : IsIntegral ℤ (algebraMap ℚ (M ℚ) (A i j)) :=
      (Algebra.IsIntegral.isIntegral (R:=ℤ) (⟨_,here⟩ : O)).map O.val
    have hy := IsIntegral.tower_bot (algebraMap ℚ (M ℚ)).injective hi
    simpa using (isIntegrallyClosed_iff ℚ).mp (inferInstance : IsIntegrallyClosed ℤ) hy
  choose z hz using all
  exact ⟨of z,Matrix.ext fun i j => (incApply _ _ _).trans (hz i j)⟩

def realSplit : M ℝ ≃ₐ[ℝ] M ℝ where
  toFun := split
  invFun A := !![A 0 0, 2 * A 0 1; A 1 0 / 2, A 1 1]
  left_inv A := by ext i j; fin_cases i <;> fin_cases j <;> simp [split]; ring
  right_inv A := by ext i j; fin_cases i <;> fin_cases j <;> simp [split]; ring
  map_mul' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [split,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  map_add' A B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [split] <;> ring
  commutes' x := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [split,Matrix.algebraMap_eq_diagonal]

lemma transposeReal (A : M ℚ) :
    realSplit (realMap (adj A)) = (realSplit (realMap A))ᵀ := by
  change split (realMap (adj A)) = (split (realMap A))ᵀ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [split,realMap,adj,RingHom.mapMatrix_apply] <;> ring

lemma twice : Function.Involutive adj := by
  intro A
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj] ; ring

lemma adjMul (A B : M ℚ) : adj (A*B) = adj B * adj A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
end
end OMA.S_mo_93591

namespace OMA.S_mo_93591
noncomputable section
open WeierstrassCurve Matrix
open scoped Classical TensorProduct nonZeroDivisors

variable (K : Type) [Field K]

def integerAction : M ℤ →+* AddMonoid.End (pts K) where
  toFun X := AddMonoidHom.mk' (fun v j => ∑ k, X j k • v k) (by
    intro a b
    funext j
    simp [smul_add,Finset.sum_add_distrib])
  map_add' A B := by
    apply AddMonoidHom.ext
    intro v
    funext j
    change (∑ k, (A j k + B j k) • v k) = (∑ k, A j k • v k) + ∑ k, B j k • v k
    simp [add_smul,Finset.sum_add_distrib]
  map_zero' := by
    apply AddMonoidHom.ext
    intro v
    funext j
    change (∑ k, (0:ℤ) • v k) = 0
    simp
  map_one' := by
    apply AddMonoidHom.ext
    intro v
    funext j
    change (∑ k, (1 : M ℤ) j k • v k) = v j
    simp [Matrix.one_apply,ite_smul]
  map_mul' A B := by
    apply AddMonoidHom.ext
    intro v
    funext j
    change (∑ k, (A*B) j k • v k) = ∑ l, A j l • ∑ k, B l k • v k
    simp only [Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
    exact Finset.sum_comm

lemma onVector (A : M ℤ) (v : pts K) (j : Fin 2) :
    integerAction K A v j = ∑ k, A j k • v k := rfl

variable [IsAlgClosed K]

lemma liftPower (T : (curve K).Point) (n : ℕ) :
    ∃ X : (curve K).Point, (2:ℕ)^n • X = T := by
  induction n with
  | zero => exact ⟨T,by simp⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := halves K x
    exact ⟨y,by rw [pow_succ,mul_smul,hy,hx]⟩

/-- A test point for every possible denominator in rational endomorphisms. -/
lemma exactTwo (c : ℤ) (hc : c ≠ 0) :
    ∃ X : (curve K).Point, c • X ≠ 0 ∧ (2:ℕ) • c • X = 0 := by
  obtain ⟨T,nt,ht⟩ := twoPoint K
  obtain ⟨n,d,hd,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hc) 2 (by decide)
  obtain ⟨x,hx⟩ := liftPower K T n
  obtain ⟨r,hr⟩ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hd)
  have ee : c.natAbs • x = T := by
    rw [e,mul_comm,mul_smul,hx,hr,add_smul,mul_comm 2,mul_smul,ht,smul_zero,zero_add,one_smul]
  refine ⟨x,?_⟩
  rcases Int.natAbs_eq c with h|h
  · rw [h,natCast_zsmul,ee]
    exact ⟨nt,ht⟩
  · rw [h,neg_zsmul,natCast_zsmul,ee]
    exact ⟨neg_ne_zero.mpr nt,by rw [smul_neg,ht,neg_zero]⟩

lemma faithful : Function.Injective (integerAction K) := by
  intro A B e
  ext i j
  by_contra ne
  obtain ⟨X,nX,_⟩ := exactTwo K _ (sub_ne_zero.mpr ne)
  let v : pts K := fun k => if j = k then X else 0
  have h := congrArg (fun a : AddMonoid.End (pts K) => a v i) e
  change integerAction K A v i = integerAction K B v i at h
  simp [onVector,v,smul_ite] at h
  exact nX (by rw [sub_smul,h,sub_self])

lemma noQuarter (T : AddMonoid.End (pts K)) :
    (4:ℕ) • rational T ≠ rational (integerAction K (single 1 0 1)) := by
  intro eq
  rw [← map_nsmul] at eq
  obtain ⟨c,hc⟩ := (IsLocalizedModule.eq_iff_exists ℤ⁰ (TensorProduct.mk ℤ ℚ (AddMonoid.End (pts K)) 1)).mp eq
  obtain ⟨X,nX,hX⟩ := exactTwo K c.val (nonZeroDivisors.ne_zero c.property)
  let v : pts K := ![X,0]
  have k : (4:ℕ) • c.val • v = 0 := by
    have hx : (2:ℕ) • c.val • v = 0 := by
      funext i
      fin_cases i
      · exact hX
      · change (2:ℕ) • c.val • (0 : (curve K).Point) = 0
        simp
    rw [show (4:ℕ)=2*2 by decide,mul_smul,hx,smul_zero]
  have hv : c.val • ((4:ℕ) • T v) =
      c.val • (integerAction K (single 1 0 1) v) :=
    congrArg (fun f : AddMonoid.End (pts K) => f v) hc
  rw [smul_comm,← map_zsmul,← map_nsmul,k,map_zero] at hv
  have z := congrFun hv 1
  change 0 = c.val • integerAction K (single 1 0 1) v 1 at z
  simp [onVector,v,single_apply] at z
  exact nX z.symm
end
end OMA.S_mo_93591

open OMA.S_mo_93591 Matrix
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_93591.main := by
  refine ⟨integerEmbed,finiteOrder,fullSpan,fun O _ h => maximal O h,
    ⟨realSplit,fun _ => rfl,transposeReal⟩,twice,adjMul,?_⟩
  intro K _ _
  refine ⟨smooth K,integerAction K,onVector K,faithful K,?_⟩
  intro D _ e dual ok
  have adjoint : (4:ℕ) • adj (inc (single 0 1 1)) = inc (single 1 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [adj,incApply,single_apply,Matrix.smul_apply]
  exact noQuarter K _ (ok _ _ 4 (by decide) adjoint)
