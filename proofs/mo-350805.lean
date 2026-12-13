import OMAStatements.S_mo_350805

namespace OMA.S_mo_350805
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (A B : Op V)

lemma zeroLocal : degreeZeroLocal A B ↔ K A = K B := by
  constructor
  · rintro ⟨_,_,h,k⟩
    exact le_antisymm (fun x hx => h ⟨x,hx⟩) (fun y hy => k ⟨y,hy⟩)
  · intro e
    have h (x : K A) : B x = 0 := (show (x:V) ∈ K B by rw [←e]; exact x.property)
    have k (y : K B) : A y = 0 := (show (y:V) ∈ K A by rw [e]; exact y.property)
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,h,k⟩
    · intro a b he
      exact Subtype.ext (Prod.ext he (Subtype.ext
        (a.property.1.symm.trans ((congrArg Subtype.val he).trans b.property.1))))
    · intro x
      exact ⟨⟨(x,⟨x,h x⟩),rfl,h x,x.property⟩,rfl⟩
    · intro a b he
      exact Subtype.ext (Prod.ext (Subtype.ext
        (a.property.1.trans ((congrArg Subtype.val he).trans b.property.1.symm))) he)
    · intro y
      exact ⟨⟨(⟨y,k y⟩,y),rfl,y.property,k y⟩,rfl⟩

lemma complexOne (u : K A) (v : K B) (w : V) :
    boundary A B u v w → closedOne A B u v w := by
  rintro ⟨x,y,hx,hy,rfl⟩
  have ax : A x = 0 := x.property
  have by' : B y = 0 := y.property
  exact ⟨by rw [map_sub,ax,hy,zero_sub],by rw [map_sub,hx,by',sub_zero]⟩

lemma exactOne (hh : ∀ x, A (B x) = B (A x)) :
    acyclicOne A B ↔ K (A * B) = K A ⊔ K B := by
  constructor
  · intro h
    apply le_antisymm
    · intro w hw
      change A (B w) = 0 at hw
      let u : K A := ⟨B w,hw⟩
      let v : K B := ⟨-A w,by rw [LinearMap.mem_ker,map_neg,← hh,hw,neg_zero]⟩
      have hv : A w = -(v:V) := (neg_neg _).symm
      obtain ⟨x,y,_,_,e⟩ := h u v w ⟨hv,rfl⟩
      exact Submodule.mem_sup.mpr ⟨x,x.property,-(y:V),neg_mem y.property,
        (sub_eq_add_neg _ _).symm.trans e⟩
    · apply sup_le
      · intro x hx
        change A x = 0 at hx
        change A (B x) = 0
        rw [hh,hx,map_zero]
      · intro y hy
        change B y = 0 at hy
        change A (B y) = 0
        rw [hy,map_zero]
  · intro h u v w hw
    obtain ⟨a,b⟩ := hw
    have m : w ∈ K (A*B) := by
      change A (B w) = 0
      rw [b]
      exact u.property
    rw [h] at m
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp m
    change A x = 0 at hx
    change B y = 0 at hy
    rw [map_add,hx,zero_add] at a
    rw [map_add,hy,add_zero] at b
    exact ⟨⟨x,hx⟩,⟨-y,by rw [LinearMap.mem_ker,map_neg,hy,neg_zero]⟩,
      b,by change A (-y) = _; rw [map_neg,a,neg_neg],sub_neg_eq_add _ _⟩

lemma reduce (hh : ∀ x, A (B x) = B (A x)) (h : K A = K B) :
    K (A^2) = K (A*B) ∧ K (B^2) = K (A*B) := by
  constructor
  · ext x
    rw [pow_two]
    change A (A x) = 0 ↔ A (B x) = 0
    rw [hh]
    exact show A x ∈ K A ↔ A x ∈ K B from by rw [h]
  · ext x
    rw [pow_two]
    exact show B x ∈ K B ↔ B x ∈ K A from by rw [h]

lemma answer (hh : ∀ x, A (B x) = B (A x)) :
    middleLocal A B ↔ K A = K B ∧ K (A^2) = K A ∧ K (B^2) = K B := by
  rw [middleLocal,zeroLocal,exactOne A B hh]
  apply and_congr_right
  intro h
  obtain ⟨j,k⟩ := reduce A B hh h
  rw [j,k,h,sup_idem,and_self]
end
end OMA.S_mo_350805
open OMA.S_mo_350805

theorem OMA.solution : type_of% @OMA.S_mo_350805.main := by
  intro V _ _ T U h
  have eq (x : V) : delta T (delta U x) = delta U (delta T x) := by
    change T (U x - x) - (U x - x) = U (T x - x) - (T x - x)
    rw [map_sub,map_sub,h]
    abel
  exact ⟨complexOne _ _,zeroLocal _ _,exactOne _ _ eq,answer _ _ eq⟩
