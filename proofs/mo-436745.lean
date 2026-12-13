import OMAStatements.S_mo_436745

open OMA.S_mo_436745 Module Polynomial
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_436745.main := by
  intro p hp K _ _ V _ _ _ F semi
  let s := {v : V | F v = v}
  obtain ⟨b,sub,sp,ind⟩ := exists_linearIndependent K s
  have := ind.finite
  let _ := Fintype.ofFinite b
  have ex (v : fixed F) : ∃ f : b → K, ∑ i, f i • i.val = v.val := by
    rw [← Submodule.mem_span_range_iff_exists_fun K,
      show Set.range (Subtype.val : b → V) = b from Subtype.range_coe,sp]
    exact Submodule.subset_span v.property
  choose f hf using ex
  let P : K[X] := X^p-X
  have dg : P.natDegree = p := by
    unfold P
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hp.out.one_lt]),natDegree_X_pow]
  have np : P ≠ 0 := by intro z; rw [z,natDegree_zero] at dg;exact hp.out.ne_zero dg.symm
  let t := P.roots.toFinset
  have rt (v : fixed F) (i : b) : f v i ∈ t := by
    have e := congrArg F (hf v)
    rw [map_sum,v.property] at e
    have H : ∑ i : b, ((f v i)^p - f v i) • i.val = (0:V) := by
      simp only [sub_smul,Finset.sum_sub_distrib,hf]
      rw [sub_eq_zero,←e]
      exact Finset.sum_congr rfl (fun j _ => by rw [semi,show F j.val = j.val from sub j.property])
    have z := Fintype.linearIndependent_iff.mp ind _ H i
    exact Multiset.mem_toFinset.mpr ((mem_roots np).mpr (by simp [P,IsRoot.def,sub_eq_zero.mp z]))
  let enc : fixed F → b → t := fun v i => ⟨f v i,rt v i⟩
  have inj : Function.Injective enc := by
    intro x y eq
    have e : f x = f y := funext fun i => congrArg Subtype.val (congrFun eq i)
    exact Subtype.ext ((hf x).symm.trans (by rw [e,hf]))
  refine ⟨Finite.of_injective enc inj,?_,?_⟩
  · have h := Nat.card_le_card_of_injective enc inj
    rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=↥t),Nat.card_eq_fintype_card (α:=↥b),Fintype.card_coe] at h
    have lt : t.card ≤ p := (Multiset.toFinset_card_le _).trans ((card_roots' P).trans dg.le)
    exact h.trans ((Nat.pow_le_pow_left lt _).trans
      (Nat.pow_le_pow_right hp.out.pos ind.fintype_card_le_finrank))
  · intro L _ _
    refine ⟨inferInstance,?_,?_⟩
    · intro a h
      funext i
      have e := h (fun j => if j=i then 1 else 0)
      simpa [traceOn,LinearMap.sum_apply] using e
    · intro W _ _ G _ e he
      let u : fixed F ≃ fixed G :=
        { toFun := onFixed F G e he
          invFun y := ⟨e.symm y.val, e.injective (by rw [he,e.apply_symm_apply,y.property])⟩
          left_inv x := Subtype.ext (e.symm_apply_apply _)
          right_inv x := Subtype.ext (e.apply_symm_apply _) }
      let h : (fixed G → L) ≃ₐ[L] (fixed F → L) :=
        { toFun := fun a x => a (u x)
          invFun := fun a y => a (u.symm y)
          left_inv := by intro a;funext y;simp
          right_inv := by intro a;funext x;simp
          map_mul' := fun _ _ => rfl
          map_add' := fun _ _ => rfl
          commutes' := fun _ => rfl }
      refine ⟨h,fun _ _ => rfl,fun a => ?_⟩
      simp only [traceOn,LinearMap.sum_apply,LinearMap.proj_apply]
      exact Fintype.sum_equiv u _ _ fun _ => rfl
