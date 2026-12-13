import OMAStatements.S_mo_230624

namespace OMA.S_mo_230624
noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
variable {K : Type} [Field K] {r m d : ℕ} (B : M r K)
  (special : Bool) (f : Fin m → Dual K (lie B))
  (a : Fin m → Dual K (M r K)) (e : Basis (Fin d) K (lie B))

def back (g : M r K) := B⁻¹ * gᵀ * B

lemma inverses (hb : IsUnit B.det) {g : M r K} (hg : gᵀ * B * g = B) :
    back B g * g = 1 ∧ g * back B g = 1 := by
  have h : back B g * g = 1 := by
    unfold back
    rw [mul_assoc B⁻¹,mul_assoc B⁻¹,hg,Matrix.nonsing_inv_mul B hb]
  exact ⟨h,mul_eq_one_comm.mp h⟩

lemma stays (g h : M r K) (gh : g*h = 1) (pres : gᵀ*B*g = B) (Y : lie B) :
    h * Y.val * g ∈ lie B := by
  have l : B*h = gᵀ*B := by
    calc
      B*h = (gᵀ*B*g)*h := by rw [pres]
      _ = gᵀ*B := by rw [mul_assoc,gh,mul_one]
  have v : hᵀ*B = B*g := by
    calc
      hᵀ*B = hᵀ*(gᵀ*B*g) := by rw [pres]
      _ = B*g := by rw [← mul_assoc,← mul_assoc,← transpose_mul,gh,transpose_one,one_mul]
  have y : Y.valᵀ * B + B*Y.val = 0 := Y.property
  change (h * Y.val * g)ᵀ * B + B * (h * Y.val * g) = 0
  rw [transpose_mul,transpose_mul,mul_assoc,mul_assoc,v,← mul_assoc B,← mul_assoc B,l]
  simpa only [mul_add,add_mul,mul_zero,zero_mul,mul_assoc] using
    congrArg (fun X => gᵀ * X * g) y

def testForm (g : Fin m → M r K) : Dual K (lie B) where
  toFun Y := ∑ i, a i (back B (g i) * Y.val * g i)
  map_add' _ _ := by simp [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

lemma solveIff (hb : IsUnit B.det) (ha : ∀ i, (a i).comp (lie B).subtype = f i) :
    solves B special f ↔ ∃ g : Fin m → M r K,
      (∀ i, (g i)ᵀ * B * g i = B) ∧
      (∀ i, special = true → (g i).det = 1) ∧
      ∀ j, ∑ i, a i (back B (g i) * (e j).val * g i) = 0 := by
  have apply (i : Fin m) (Y : lie B) : a i Y.val = f i Y := DFunLike.congr_fun (ha i) Y
  constructor
  · rintro ⟨g,h,p,s⟩
    refine ⟨g,fun i => (p i).2.2.1,fun i => (p i).2.2.2,?_⟩
    intro j
    obtain ⟨z,hz,eq⟩ := s (e j)
    rw [← eq]
    apply Finset.sum_congr rfl
    intro i _
    have hh : back B (g i) = h i := by
      have hg := (inverses B hb (p i).2.2.1).1
      calc
        _ = back B (g i) * (g i * h i) := by rw [(p i).1,mul_one]
        _ = h i := by rw [← mul_assoc,hg,one_mul]
    rw [hh,← hz i,apply]
  · rintro ⟨g,p,t,q⟩
    have zero : testForm B a g = 0 := e.ext fun j => q j
    let h := fun i => back B (g i)
    have r (i) := inverses B hb (p i)
    refine ⟨g,h,fun i => ⟨(r i).2,(r i).1,p i,t i⟩,?_⟩
    intro Y
    let Z := fun i => (⟨_,stays B (g i) (h i) (r i).2 (p i) Y⟩ : lie B)
    refine ⟨Z,fun _ => rfl,?_⟩
    simp_rw [← apply]
    exact DFunLike.congr_fun zero Y
end
end OMA.S_mo_230624

namespace OMA.S_mo_230624
noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
variable {K : Type} [Field K] {r m d : ℕ}

lemma solvable [IsAlgClosed K] (S : Set (P m r K)) :
    (1 : P m r K) ∉ Ideal.span S ↔ ∃ x : Vars m r → K, ∀ p ∈ S, aeval x p = 0 := by
  rw [← Ideal.ne_top_iff_one]
  constructor
  · intro h
    obtain ⟨J,hJ,le⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨x,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
    exact ⟨x,fun p hp => (mem_vanishingIdeal_singleton_iff x _).mp (le (Ideal.subset_span hp))⟩
  · rintro ⟨x,h⟩ e
    have le : Ideal.span S ≤ vanishingIdeal K {x} :=
      Ideal.span_le.mpr (fun p hp => (mem_vanishingIdeal_singleton_iff x _).mpr (h _ hp))
    have u := (mem_vanishingIdeal_singleton_iff x _).mp
      (le (show (1 : P m r K) ∈ Ideal.span S by rw [e];trivial))
    simp at u

variable (x : Vars m r → K)
def mat (i : Fin m) : M r K := of fun j k => x (i,j,k)
lemma evalSymb (i : Fin m) : (aeval x).mapMatrix (symb (K:=K) (r:=r) i) = mat x i := by
  ext j k
  simp [AlgHom.mapMatrix_apply,symb,mat]
lemma evalConst (B : M r K) : (aeval x).mapMatrix (embed m B) = B := by
  ext j k
  simp [AlgHom.mapMatrix_apply,embed]
lemma evalTrans (A : M r (P m r K)) :
    (aeval x).mapMatrix Aᵀ = ((aeval x).mapMatrix A)ᵀ := rfl

lemma evalPair (a : Dual K (M r K)) (A : M r (P m r K)) :
    aeval x (pairing a A) = a ((aeval x).mapMatrix A) := by
  rw [pairing,matrix_eq_sum_single ((aeval x).mapMatrix A)]
  simp only [map_sum,map_mul,aeval_C]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]
  change _ = a (single j k (aeval x (A j k)))
  rw [show single j k (aeval x (A j k)) = (aeval x (A j k)) • (single j k (1:K)) by
    rw [smul_single,smul_eq_mul,mul_one], map_smul,smul_eq_mul]; rfl

lemma checked (B : M r K) (special : Bool)
    (a : Fin m → Dual K (M r K)) (e : Basis (Fin d) K (lie B)) :
    (∀ p ∈ equations B special a e, aeval x p = 0) ↔
      (∀ i, (mat x i)ᵀ * B * mat x i = B) ∧
      (∀ i, special = true → (mat x i).det = 1) ∧
      ∀ j, ∑ i, a i (back B (mat x i) * (e j).val * mat x i) = 0 := by
  have entry (A : M r (P m r K)) (j k) : aeval x (A j k) = (aeval x).mapMatrix A j k := rfl
  have eqn (i : Fin m) (j k : Fin r) :
      aeval x (((symb (K:=K) (r:=r) i)ᵀ * embed m B * symb (K:=K) (r:=r) i - embed m B) j k) = 0 ↔
      ((mat x i)ᵀ * B * mat x i) j k = B j k := by
    rw [entry,map_sub,map_mul,map_mul,evalConst,evalSymb,evalTrans,evalSymb,Matrix.sub_apply,sub_eq_zero]
  have de (i : Fin m) :
      aeval x (if special then (symb (K:=K) (r:=r) i).det - 1 else 0) = 0 ↔
        (special = true → (mat x i).det = 1) := by
    cases special
    · simp
    · rw [if_pos rfl,map_sub,map_one,AlgHom.map_det,evalSymb,sub_eq_zero]
      simp
  simp only [equations,Set.mem_union,or_imp,forall_and,Set.forall_mem_range,Prod.forall,eqn,de]
  simp only [map_sum,evalPair,map_mul,evalConst,evalTrans,evalSymb,back]
  simp only [Matrix.ext_iff,and_assoc]

end
end OMA.S_mo_230624

open OMA.S_mo_230624
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_230624.main := by
  intro K _ _ _ m r B hb special f
  constructor
  · choose a ha using fun i => (f i).exists_extend
    exact ⟨a,ha⟩
  · intro a ha d e
    refine ⟨((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _),?_⟩
    rw [solveIff B special f a e hb ha,solvable]
    simp_rw [checked _ B special a e]
    constructor
    · rintro ⟨g,h⟩
      exact ⟨fun t => g t.1 t.2.1 t.2.2,h⟩
    · rintro ⟨x,h⟩
      exact ⟨mat x,h⟩
