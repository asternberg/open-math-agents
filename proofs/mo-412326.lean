import OMAStatements.S_mo_412326

/-!
# A finite witness bound for failed distributivity

A finite distributive module is cyclic by a minimal supplement argument.
A nonsplit embedding from a finite module stays nonsplit in a small
submodule. Otherwise the linear relations defining a retraction are
consistent by the dual argument below. Iterating nonsplit maps between
short indecomposables while keeping one vector alive contradicts rank
decrease, in the spirit of the Harada–Sai lemma. This proves the
cutoff for all indecomposables without a no-gaps input.
-/

namespace OMA.S_mo_412326
open Module Submodule
variable {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
variable (K) in
lemma subfinite [FiniteDimensional K M] (P : Submodule A M) : FiniteDimensional K P :=
  inferInstanceAs (FiniteDimensional K (P.restrictScalars K))

variable (K) in
lemma below [FiniteDimensional K M] {P Q : Submodule A M} (h : P < Q) :
    finrank K P < finrank K Q :=
  Submodule.finrank_lt_finrank_of_lt ((Submodule.restrictScalars_lt K).mpr h)

variable (K) in
lemma belowTop [FiniteDimensional K M] {P : Submodule A M} (h : P ≠ ⊤) :
    finrank K P < finrank K M := by
  apply Submodule.finrank_lt (s:=P.restrictScalars K)
  intro he
  apply h
  exact top_le_iff.mp ((Submodule.restrictScalars_le K).mp (by rw [he]; exact le_top))

lemma projIff : noProjector A M ↔ indiv A M := by
  constructor
  · intro h P Q i
    let f := P.projection Q i
    have hp (x : M) (hx : x ∈ P) : f x = x := by
      exact congrArg (fun y : P => y.val) (projectionOnto_apply_left i ⟨x,hx⟩)
    have hq (x : M) (hx : x ∈ Q) : f x = 0 := projection_apply_of_mem_right i hx
    have eq : f.comp f = f := LinearMap.ext fun x => hp _ (P.projectionOnto Q i x).property
    rcases h f eq with he|he
    · left
      exact (Submodule.eq_bot_iff P).mpr fun x hx => by simpa [he] using (hp x hx).symm
    · right
      exact (Submodule.eq_bot_iff Q).mpr fun x hx => by simpa [he] using hq x hx
  · intro h f hf
    have eval (x : M) : f (f x) = f x := DFunLike.congr_fun hf x
    have c : IsCompl (LinearMap.range f) (LinearMap.ker f) := by
      constructor
      · apply Submodule.disjoint_def.mpr
        rintro _ ⟨x,rfl⟩ hi
        exact (eval x).symm.trans (LinearMap.mem_ker.mp hi)
      · apply codisjoint_iff.mpr
        apply top_le_iff.mp
        intro x _
        exact mem_sup.mpr ⟨f x,⟨x,rfl⟩,x-f x,LinearMap.mem_ker.mpr
          (by rw [map_sub,eval,sub_self]),by abel⟩
    rcases h _ _ c with a|a
    · exact Or.inl (LinearMap.range_eq_bot.mp a)
    · exact Or.inr (LinearMap.ext fun x => LinearMap.ker_eq_bot.mp a (eval x))

lemma splitIff : distr A M ↔ splitting A M := by
  constructor
  · intro h x y
    have ht : x+y ∈ (A ∙ (x+y)) ⊓ ((A ∙ x) ⊔ (A ∙ y)) :=
      ⟨mem_span_singleton_self _,mem_sup.mpr
        ⟨x,mem_span_singleton_self _,y,mem_span_singleton_self _,rfl⟩⟩
    rw [h] at ht
    obtain ⟨u,hu,v,hv,he⟩ := mem_sup.mp ht
    obtain ⟨a,ha⟩ := mem_span_singleton.mp hu.1
    obtain ⟨b,hb⟩ := mem_span_singleton.mp hu.2
    obtain ⟨c,hc⟩ := mem_span_singleton.mp hv.2
    exact ⟨a,b,c,ha.trans hb.symm,by rw [sub_smul,one_smul,ha,hc,← he]; abel⟩
  · intro h U V W
    apply le_antisymm
    · intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hz.2
      obtain ⟨a,b,c,ha,hc⟩ := h x y
      exact mem_sup.mpr ⟨_,⟨U.smul_mem a hz.1,by rw [ha];exact V.smul_mem _ hx⟩,
        _,⟨U.smul_mem (1-a) hz.1,by rw [hc];exact W.smul_mem _ hy⟩,
        by rw [← add_smul,add_sub_cancel,one_smul]⟩
    · exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
end OMA.S_mo_412326

namespace OMA.S_mo_412326
open Module Submodule
variable {K A M : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

variable (K) in
lemma joinCyclic [FiniteDimensional K M] (h : distr A M) (x y : M) :
    ∃ z : M, A ∙ x ⊔ A ∙ y ≤ A ∙ z := by
  classical
  let P := A ∙ x
  let U := P ⊔ A ∙ y
  let s : Set (Submodule A M) := {Q | P ⊔ Q = U}
  have ne : s.Nonempty := ⟨A ∙ y,rfl⟩
  obtain ⟨Q,hQ,minQ⟩ := (measure (fun R : Submodule A M => finrank K R)).wf.has_min s ne
  change P ⊔ Q = U at hQ
  have inU : y ∈ P ⊔ Q := by rw [hQ]; exact mem_sup_right (mem_span_singleton_self y)
  obtain ⟨a,ha,b,hb,e⟩ := mem_sup.mp inU
  let W := A ∙ (x+b)
  have hw : x+b ∈ W := mem_span_singleton_self _
  have hx : x ∈ P := mem_span_singleton_self _
  have hw' : W ≤ U := by
    apply (span_singleton_le_iff_mem _ _).mpr
    rw [← hQ]
    exact mem_sup.mpr ⟨x,hx,b,hb,rfl⟩
  have eq : P ⊔ W = U := by
    refine le_antisymm (sup_le le_sup_left hw') (sup_le le_sup_left ?_)
    apply (span_singleton_le_iff_mem _ _).mpr
    exact mem_sup.mpr ⟨a-x,P.sub_mem ha hx,x+b,hw,by rw [← e];abel⟩
  have hq : P ⊔ (Q ⊓ W) = U := by
    have hQP : Q ≤ P ⊔ W := by rw [eq,← hQ];exact le_sup_right
    have r := h Q P W
    rw [inf_eq_left.mpr hQP] at r
    refine le_antisymm ((sup_le_sup_left (show Q ⊓ W ≤ Q from inf_le_left) P).trans hQ.le) ?_
    rw [← hQ]
    exact sup_le le_sup_left (r.le.trans (sup_le_sup (show Q ⊓ P ≤ P from inf_le_right) le_rfl))
  have sub : Q ≤ W := by
    by_contra d
    have lt : Q ⊓ W < Q := lt_of_le_of_ne inf_le_left (fun he => d (he ▸ (inf_le_right : Q ⊓ W ≤ W)))
    exact minQ _ hq (below K lt)
  have hxx : x ∈ W := by simpa only [add_sub_cancel_right] using W.sub_mem hw (sub hb)
  refine ⟨x+b,?_⟩
  change U ≤ W
  rw [← hQ]
  exact sup_le ((span_singleton_le_iff_mem _ _).mpr hxx) sub

variable (K) in
lemma cyclic [FiniteDimensional K M] (h : distr A M) : ∃ x : M, A ∙ x = ⊤ := by
  classical
  let p := fun n : ℕ => ∃ x : M, finrank K (A ∙ x) = n
  have b (x : M) : finrank K (A ∙ x) ≤ finrank K M :=
    Submodule.finrank_le (restrictScalars K (A ∙ x))
  obtain ⟨x,hx⟩ := Nat.findGreatest_spec (b 0)
    (show p (finrank K (A ∙ (0:M))) from ⟨0,rfl⟩)
  refine ⟨x,top_le_iff.mp ?_⟩
  intro y _
  obtain ⟨z,hz⟩ := joinCyclic K h x y
  have sub : A ∙ x ≤ A ∙ z := le_sup_left.trans hz
  have le : finrank K (A ∙ z) ≤ finrank K (A ∙ x) :=
    (Nat.le_findGreatest (b z) (show p _ from ⟨z,rfl⟩)).trans hx.ge
  have e := sub.eq_of_not_lt (fun h => le.not_gt (below K h))
  rw [e]
  exact hz (mem_sup_right (mem_span_singleton_self y))

variable (K) in
lemma smallDistr [FiniteDimensional K M] [FiniteDimensional K A] (h : distr A M) :
    finrank K M ≤ finrank K A := by
  obtain ⟨x,hx⟩ := cyclic K h
  let u := (LinearMap.toSpanSingleton A M x).restrictScalars K
  refine LinearMap.finrank_le_finrank_of_surjective (show Function.Surjective u from ?_)
  intro y
  have h : y ∈ A ∙ x := by rw [hx];exact mem_top
  exact mem_span_singleton.mp h

end OMA.S_mo_412326

namespace OMA.S_mo_412326
open Module Submodule
noncomputable section
variable {K U V : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- A linear functional vanishing on a kernel factors through the map,
even for infinite dimensional vector spaces. -/
lemma factorThru (f : U →ₗ[K] V) (l : U →ₗ[K] K)
    (h : ∀ x, f x = 0 → l x = 0) : ∃ g : V →ₗ[K] K, ∀ x, g (f x) = l x := by
  have sub : LinearMap.ker f ≤ LinearMap.ker l := fun x hx => h _ hx
  let r := (Submodule.liftQ (LinearMap.ker f) l sub).comp
    (f.quotKerEquivRange.symm.toLinearMap)
  obtain ⟨g,hg⟩ := LinearMap.exists_extend r
  refine ⟨g,fun x => ?_⟩
  have z := DFunLike.congr_fun hg (f.quotKerEquivRange (Submodule.Quotient.mk x))
  simpa [LinearMap.comp_apply,r] using z

variable {A M X I J : Type} [Ring A] [Algebra K A] [AddCommGroup M] [Module A M]
    [Module K M] [IsScalarTower K A M] [AddCommGroup X] [Module A X] [Module K X]
    [IsScalarTower K A X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (b : Basis I K X) (a : Basis J K A) (f : X →ₗ[A] M)

def col (i : I) : M →ₗ[K] I → M := LinearMap.single K (fun _ => M) i

omit [Fintype I] in
lemma colVal (i : I) (m : M) (k : I) : col (K:=K) i m k = if k=i then m else 0 := by
  simp [col,LinearMap.single_apply,Pi.single_apply]

def defects (a₀ : A) (i : I) (m : M) : I → M :=
  col (K:=K) i (a₀ • m) - ∑ j, b.coord i (a₀ • b j) • col (K:=K) j m

lemma comm (c : K) (a₀ : A) (m : M) : a₀ • c • m = c • a₀ • m := by
  rw [← IsScalarTower.algebraMap_smul A c m,← mul_smul, ← Algebra.commutes,
    mul_smul, IsScalarTower.algebraMap_smul]

def relations : ((J × I → M) × (I → X)) →ₗ[K] (I → M) where
  toFun z := (fun i => f (z.2 i)) + ∑ l : J × I, defects b (a l.1) l.2 (z.1 l)
  map_add' z w := by
    have aux (a₀ : A) (i : I) (x y : M) :
        defects b a₀ i (x+y) = defects b a₀ i x + defects b a₀ i y := by
      simp only [defects,smul_add,map_add,Finset.sum_add_distrib]
      abel
    simp only [Prod.fst_add, Prod.snd_add,Pi.add_apply,map_add,aux,Finset.sum_add_distrib]
    rw [← Pi.add_def]
    abel
  map_smul' c z := by
    have aux (a₀ : A) (i : I) (x : M) : defects b a₀ i (c • x) = c • defects b a₀ i x := by
      simp only [defects,comm c,map_smul,smul_sub,Finset.smul_sum]
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,aux,RingHom.id_apply,
      smul_add,Finset.smul_sum]
    congr 1
    funext i
    exact (f.restrictScalars K).map_smul c (z.2 i)

def traceVec : ((J × I → M) × (I → X)) →ₗ[K] K where
  toFun z := ∑ i, b.coord i (z.2 i)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

def obs (H : M →ₗ[K] X) : (I → M) →ₗ[K] K where
  toFun z := ∑ i, b.coord i (H (z i))
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

lemma obs_col (H : M →ₗ[K] X) (m : M) (i : I) :
    obs b H (col (K:=K) i m) = b.coord i (H m) := by
  change (∑ j, b.coord j (H (col (K:=K) i m j))) = _
  rw [Finset.sum_eq_single i]
  · simp [colVal]
  · intro j _ hji
    simp [colVal,hji]
  · simp

omit [DecidableEq I] in
lemma expansion (y : X) (r : A) (i : I) :
    ∑ j, b.coord i (r • b j) * b.coord j y = b.coord i (r • y) := by
  have ex : ∑ j, b.coord j y • b j = y := b.sum_repr _
  calc
    _ = b.coord i (r • ∑ j, b.coord j y • b j) := by
      rw [Finset.smul_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [comm (b.coord j y),map_smul _ (b.coord j y),smul_eq_mul,mul_comm]
    _ = _ := by rw [ex]

omit [IsScalarTower K A M] in
lemma obs_defect (H : M →ₗ[K] X) (m : M) (i : I) (r : A) (e : H (r • m)=r • H m) :
    obs b H (defects b r i m) = 0 := by
  simp only [defects,map_sub,obs_col,map_sum,map_smul,smul_eq_mul,expansion,e,sub_self]
end
end OMA.S_mo_412326

namespace OMA.S_mo_412326
open Module Submodule
noncomputable section
variable {K A M X I J : Type} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module A M]
    [Module K M] [IsScalarTower K A M] [AddCommGroup X] [Module A X] [Module K X]
    [IsScalarTower K A X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (b : Basis I K X) (a : Basis J K A) (f : X →ₗ[A] M)

def fromDual (g : (I → M) →ₗ[K] K) : M →ₗ[K] X :=
  b.equivFun.symm.toLinearMap.comp (LinearMap.pi fun i => g.comp (col i))

lemma fromDual_coord (g : (I → M) →ₗ[K] K) (i : I) (m : M) :
    b.coord i (fromDual b g m) = g (col (K:=K) i m) := by
  change b.equivFun (b.equivFun.symm (fun i => g (col (K:=K) i m))) i = _
  rw [LinearEquiv.apply_symm_apply]

lemma reconstruct (g : (I → M) →ₗ[K] K)
    (r : ∀ z, g (relations b a f z) = traceVec b z) :
    ∃ H : M →ₗ[A] X, H.comp f = LinearMap.id := by
  have elim (j : J) (i : I) (m : M) : g (defects b (a j) i m) = 0 := by
    have e := r (Pi.single (j,i) m, 0)
    have hz (r : A) (k : I) : defects b r k (0:M) = 0 := by simp [defects]
    change g ((fun k : I => f 0) + ∑ l : J × I, defects b (a l.1) l.2 (Pi.single (j,i) m l)) =
      ∑ k : I, b.coord k 0 at e
    rw [Finset.sum_eq_single (j,i)] at e
    · simpa [show (fun _ : I => (0:M)) = 0 from rfl] using e
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk,hz]
    · simp
  have back (m : X) (i : I) : g (col (K:=K) i (f m)) = b.coord i m := by
    have e := r (0,Pi.single i m)
    have e1 : (fun k => f ((Pi.single i m : I → X) k)) = col (K:=K) i (f m) := by
      funext k
      by_cases h : k=i <;> simp [h,colVal]
    change g ((fun k => f ((Pi.single i m : I → X) k)) +
        ∑ l : J × I, defects b (a l.1) l.2 (0:M)) =
        ∑ k : I, b.coord k ((Pi.single i m : I → X) k) at e
    rw [e1,Finset.sum_eq_single i] at e
    · simpa [defects] using e
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  let H := fromDual b g
  have smulB (j : J) (m : M) : H (a j • m) = a j • H m := by
    rw [b.ext_elem_iff]
    intro i
    change b.coord i (fromDual b g (a j • m)) = b.coord i (a j • fromDual b g m)
    rw [fromDual_coord,← expansion]
    simp only [fromDual_coord]
    have e := elim j i m
    simp only [defects,map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero] at e
    exact e
  have smul (x : A) (m : M) : H (x • m) = x • H m := by
    conv_lhs => rw [← a.sum_repr x]
    rw [Finset.sum_smul,map_sum]
    conv_rhs => rw [← a.sum_repr x,Finset.sum_smul]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [smul_assoc,smul_assoc,H.map_smul,smulB]
  let v : M →ₗ[A] X := { toFun:=H, map_add' := H.map_add, map_smul' := smul }
  refine ⟨v,LinearMap.ext fun y => ?_⟩
  apply (b.ext_elem_iff).mpr
  intro i
  change b.coord i (fromDual b g (f y)) = b.coord i y
  rw [fromDual_coord,back]
end
end OMA.S_mo_412326

namespace OMA.S_mo_412326
open Module Submodule
noncomputable section
variable {K A M X I J : Type} [Field K] [Ring A] [Algebra K A] [AddCommGroup M] [Module A M]
    [Module K M] [IsScalarTower K A M] [AddCommGroup X] [Module A X] [Module K X]
    [IsScalarTower K A X] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (b : Basis I K X) (a : Basis J K A) (f : X →ₗ[A] M)

def nonsplit : Prop := ¬ ∃ H : M →ₗ[A] X, H.comp f = LinearMap.id

include b in
lemma witness (h : nonsplit f) :
    ∃ v : J × I → M, ¬ ∃ H : M →ₗ[K] X,
      (∀ x, H (f x)=x) ∧ ∀ l, H (a l.1 • v l) = a l.1 • H (v l) := by
  by_contra neg
  apply h
  have van (z) (eq : relations b a f z = 0) : traceVec b z = 0 := by
    obtain ⟨v,w⟩ := z
    have hh : ∃ H : M →ₗ[K] X, (∀ x, H (f x)=x) ∧
        ∀ l : J × I, H (a l.1 • v l) = a l.1 • H (v l) := by
      by_contra hc
      exact neg ⟨v,hc⟩
    obtain ⟨H,spl,act⟩ := hh
    have e := congrArg (obs b H) eq
    have drop (l : J × I) := obs_defect b H (v l) l.2 (a l.1) (act l)
    change obs b H ((fun i => f (w i)) + ∑ l : J × I, defects b (a l.1) l.2 (v l)) = obs b H 0 at e
    simp only [map_add,map_sum,drop,Finset.sum_const_zero,add_zero,map_zero] at e
    change (∑ i, b.coord i (H (f (w i)))) = 0 at e
    simp only [spl] at e
    exact e
  obtain ⟨g,hg⟩ := factorThru (relations b a f) (traceVec b) van
  exact reconstruct b a f g hg

def cover (v : I → M) : (X × (I → A)) →ₗ[A] M :=
  f.comp (LinearMap.fst _ _ _) + (Fintype.linearCombination A v).comp (LinearMap.snd _ _ _)

omit [DecidableEq I] in
lemma cover_in (v : I → M) (x : X) : f x ∈ LinearMap.range (cover f v) :=
  ⟨(x,0),by simp [cover]⟩

lemma cover_mem (v : I → M) (i : I) : v i ∈ LinearMap.range (cover f v) := by
  refine ⟨(0,Pi.single i 1),?_⟩
  simp [cover,Fintype.linearCombination_apply,Pi.single_apply]

variable (K) in
omit [DecidableEq I] in
lemma cover_size [FiniteDimensional K X] [FiniteDimensional K A]
    (v : I → M) : FiniteDimensional K (LinearMap.range (cover f v)) ∧
      finrank K (LinearMap.range (cover f v)) ≤ finrank K X + Fintype.card I * finrank K A := by
  let l := (cover f v).rangeRestrict.restrictScalars K
  have hl : Function.Surjective l := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  refine ⟨Module.Finite.of_surjective l hl,?_⟩
  simpa [Module.finrank_prod,Module.finrank_pi_fintype] using
    LinearMap.finrank_le_finrank_of_surjective hl

variable (K) in
lemma smallWitness [FiniteDimensional K X] [FiniteDimensional K A]
    (h : nonsplit f) (le : finrank K X ≤ finrank K A) :
    ∃ (Y : Submodule A M) (u : X →ₗ[A] Y), (∀ x, (u x : M)=f x) ∧
      FiniteDimensional K Y ∧ finrank K Y ≤ limitSize (finrank K A) ∧ nonsplit u := by
  classical
  let ax := Module.finBasis K A
  obtain ⟨v,hv⟩ := witness (Module.finBasis K X) ax f h
  let Y := LinearMap.range (cover f v)
  let u := f.codRestrict Y (cover_in f v)
  obtain ⟨fy,hy⟩ := cover_size K f v
  refine ⟨Y,u,fun _ => rfl,fy,hy.trans ?_,?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fin,limitSize]
    exact Nat.add_le_add le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le))
  · rintro ⟨g,hg⟩
    let g' : (Y.restrictScalars K) →ₗ[K] X := g.restrictScalars K
    obtain ⟨H,hH⟩ := g'.exists_extend
    have onY (y : Y) : H y = g y := DFunLike.congr_fun hH y
    apply hv
    refine ⟨H,fun x => (onY (u x)).trans (DFunLike.congr_fun hg x),?_⟩
    intro l
    let z : Y := ⟨v l,cover_mem f v l⟩
    exact (onY (ax l.1 • z)).trans ((g.map_smul (ax l.1) z).trans (congrArg (fun w => ax l.1 • w) (onY z).symm))
end
end OMA.S_mo_412326

namespace OMA.S_mo_412326
open Module Submodule
noncomputable section
variable {K A U V W Z : Type} [Field K] [Ring A] [Algebra K A]
  [AddCommGroup U] [Module A U] [Module K U] [IsScalarTower K A U]
  [AddCommGroup V] [Module A V] [Module K V] [IsScalarTower K A V]
  [AddCommGroup W] [Module A W] [Module K W] [IsScalarTower K A W]
  [AddCommGroup Z] [Module A Z] [Module K Z] [IsScalarTower K A Z]

lemma noncomp {f : U →ₗ[A] V} (hf : nonsplit f) (g : V →ₗ[A] W) :
    nonsplit (g.comp f) := by
  rintro ⟨h,e⟩
  exact hf ⟨h.comp g,e⟩

variable (K) in
def rnk (f : U →ₗ[A] V) := finrank K (LinearMap.range (f.restrictScalars K))

variable (K) in
lemma ranks [FiniteDimensional K U] [FiniteDimensional K V]
    (f : U →ₗ[A] V) (g : V →ₗ[A] W) :
    rnk K (g.comp f) ≤ rnk K f ∧ rnk K (g.comp f) ≤ rnk K g := by
  let u := f.restrictScalars K
  let v := g.restrictScalars K
  change finrank K (v.comp u).range ≤ finrank K u.range ∧
    finrank K (v.comp u).range ≤ finrank K v.range
  exact ⟨by rw [LinearMap.range_comp]; exact Submodule.finrank_map_le _ _,
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)⟩

lemma chain [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W]
    (f : U →ₗ[A] V) (g : V →ₗ[A] W)
    (h : indiv A V) (n : ℕ) (hf : rnk K f ≤ n) (hg : rnk K g ≤ n)
    (hw : n ≤ rnk K (g.comp f)) {x : U} (hn : f x ≠ 0) :
    Function.Surjective f ∧ Function.Injective g := by
  let u := f.restrictScalars K
  let v := g.restrictScalars K
  have he₁ : (v.comp u).range = v.range := by
    have le : (v.comp u).range ≤ v.range := LinearMap.range_comp_le_range _ _
    have he : finrank K v.range ≤ finrank K (v.comp u).range := hg.trans hw
    exact le.eq_of_not_lt fun z => he.not_gt (Submodule.finrank_lt_finrank_of_lt z)
  have he₂ : u.ker = (v.comp u).ker := by
    have le : u.ker ≤ (v.comp u).ker := LinearMap.ker_le_ker_comp _ _
    have he : finrank K u.range ≤ finrank K (v.comp u).range := hf.trans hw
    apply le.eq_of_not_lt
    intro z
    have lt := Submodule.finrank_lt_finrank_of_lt z
    have t := u.finrank_range_add_finrank_ker
    have s := (v.comp u).finrank_range_add_finrank_ker
    omega
  have c : IsCompl f.range g.ker := by
    constructor
    · apply Submodule.disjoint_def.mpr
      rintro _ ⟨a,rfl⟩ ha
      have m : a ∈ (v.comp u).ker := ha
      rw [← he₂] at m
      exact m
    · apply codisjoint_iff.mpr
      apply top_le_iff.mp
      intro a _
      have m : v a ∈ (v.comp u).range := he₁.symm ▸ LinearMap.mem_range_self _ _
      obtain ⟨b,hb⟩ := m
      change g (f b)=g a at hb
      exact mem_sup.mpr ⟨f b, ⟨_,rfl⟩,a-f b,LinearMap.mem_ker.mpr
        (by rw [map_sub,hb,sub_self]),by abel⟩
  have ker : g.ker = ⊥ := (h _ _ c).resolve_left fun e =>
    hn ((Submodule.eq_bot_iff _).mp e _ ⟨x,rfl⟩)
  refine ⟨LinearMap.range_eq_top.mp ?_,LinearMap.ker_eq_bot.mp ker⟩
  simpa [ker] using c.sup_eq_top

lemma shrink [FiniteDimensional K U] [FiniteDimensional K V] [FiniteDimensional K W]
    [FiniteDimensional K Z] (f : U →ₗ[A] V) (g : V →ₗ[A] W) (h : W →ₗ[A] Z)
    (hv : indiv A V) (hw : indiv A W) (bad : nonsplit g) (n : ℕ)
    (hf : rnk K f ≤ n+1) (hg : rnk K g ≤ n+1) (hh : rnk K h ≤ n+1)
    {x : U} (xf : f x ≠ 0) (xg : g (f x) ≠ 0) :
    rnk K (h.comp (g.comp f)) ≤ n := by
  by_contra! ge
  have ge1 : n+1 ≤ rnk K (g.comp f) := Nat.succ_le_of_lt (ge.trans_le (ranks K (g.comp f) h).1)
  have ge2 : n+1 ≤ rnk K (h.comp g) := Nat.succ_le_of_lt (ge.trans_le (ranks K f (h.comp g)).2)
  have inj := (chain f g hv _ hf hg ge1 xf).2
  have sur := (chain g h hw _ hg hh ge2 xg).1
  let e := LinearEquiv.ofBijective g ⟨inj,sur⟩
  apply bad
  exact ⟨e.symm.toLinearMap,LinearMap.ext fun x => e.symm_apply_apply x⟩
end
end OMA.S_mo_412326

namespace OMA.S_mo_412326
open Module Submodule
noncomputable section
variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable (K A) in
lemma piece (d : ℕ) (Y : Type) [AddCommGroup Y] [Module A Y] [Module K Y] [IsScalarTower K A Y]
    [FiniteDimensional K Y] (le : finrank K Y ≤ d) (y : Y) (hy : y ≠ 0) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module A W) (_ : Module K W)
      (_ : IsScalarTower K A W) (p : Y →ₗ[A] W) (j : W →ₗ[A] Y),
      FiniteDimensional K W ∧ finrank K W ≤ d ∧ indiv A W ∧ Function.Injective j ∧ p y ≠ 0 := by
  classical
  induction d generalizing Y with
  | zero =>
    have ss : Subsingleton Y := Module.finrank_zero_iff.mp (by omega : finrank K Y = 0)
    exact (hy (Subsingleton.elim _ _)).elim
  | succ d ih =>
    by_cases h : indiv A Y
    · exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,LinearMap.id,LinearMap.id,inferInstance,le,h,Function.injective_id,hy⟩
    unfold indiv at h
    push Not at h
    obtain ⟨P,Q,c,neP,neQ⟩ := h
    have small (U V : Submodule A Y) (hc : IsCompl U V) (ne : V ≠ ⊥) :
        finrank K U ≤ d := by
      have u : U ≠ ⊤ := by
        rintro rfl
        exact ne (by simpa using hc.inf_eq_bot)
      have := belowTop K u
      omega
    have pick : ∃ (U : Submodule A Y) (p : Y →ₗ[A] U),
        finrank K U ≤ d ∧ p y ≠ 0 := by
      by_cases e : P.projectionOnto Q c y = 0
      · refine ⟨Q,Q.projectionOnto P c.symm,small _ _ c.symm neP,?_⟩
        intro he
        apply hy
        have t := projection_add_projection_eq_self c y
        change ((P.projectionOnto Q c y : P) : Y) + ((Q.projectionOnto P c.symm y : Q) : Y) = y at t
        simpa [e,he] using t.symm
      exact ⟨P,P.projectionOnto Q c,small _ _ c neQ,e⟩
    obtain ⟨U,p,ld,nn⟩ := pick
    have subU := subfinite K U
    obtain ⟨W,ag,ma,mk,st,q,j,fw,lw,hw,ij,nw⟩ := ih U ld (p y) nn
    exact ⟨W,ag,ma,mk,st,q.comp p,U.subtype.comp j,fw,lw.trans (Nat.le_succ _),hw,
      U.subtype_injective.comp ij,nw⟩

variable (K A) in
def passes : Prop :=
  ∀ (Y : Type) [AddCommGroup Y] [Module A Y] [Module K Y] [IsScalarTower K A Y]
    [FiniteDimensional K Y], finrank K Y ≤ limitSize (finrank K A) → indiv A Y → distr A Y

variable (K A) in
def moves (M : Type) [AddCommGroup M] [Module A M] (d : ℕ) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
    [FiniteDimensional K X] (j : X →ₗ[A] M), Function.Injective j →
    indiv A X → finrank K X ≤ finrank K A → ∀ x : X, x ≠ 0 →
    ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module A Y) (_ : Module K Y)
      (_ : IsScalarTower K A Y) (f : X →ₗ[A] Y) (l : Y →ₗ[A] M),
     FiniteDimensional K Y ∧ Function.Injective l ∧ indiv A Y ∧
     finrank K Y ≤ finrank K A ∧ f x ≠ 0 ∧ nonsplit f ∧ rnk K f ≤ d

end
end OMA.S_mo_412326

namespace OMA.S_mo_412326
open Module Submodule
noncomputable section
variable {K A M : Type} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]

omit [FiniteDimensional K A] [IsScalarTower K A M] [Module K M] in
lemma compress {n : ℕ} (move : moves K A M (n+1)) : moves K A M n := by
  intro X _ _ _ _ _ j ij hx dx x nx
  obtain ⟨V,av,mv,kv,tv,f,k,fv,ik,hv,dv,nf,bf,df⟩ := move X j ij hx dx x nx
  obtain ⟨W,aw,mw,kw,tw,g,l,fw,il,hw,dw,ng,bg,dg⟩ := move V k ik hv dv (f x) nf
  obtain ⟨Z,az,mz,kz,tz,h,t,fz,it,hz,dz,nh,_,dh⟩ := move W l il hw dw (g (f x)) ng
  exact ⟨Z,az,mz,kz,tz,h.comp (g.comp f),t,fz,it,hz,dz,nh,noncomp (noncomp bf g) h,
    shrink f g h hv hw bg n df dg dh nf ng⟩

omit [FiniteDimensional K A] [IsScalarTower K A M] [Module K M] in
lemma toZero (n : ℕ) (h : moves K A M n) : moves K A M 0 := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (compress h)

lemma imposs (move : moves K A M 0) (x : M) (nx : x ≠ 0) : False := by
  let l := LinearMap.toSpanSingleton A M x
  let p := l.rangeRestrict.restrictScalars K
  have onto : Function.Surjective p := by
    rintro ⟨z,a,rfl⟩
    exact ⟨a,rfl⟩
  have modF := Module.Finite.of_surjective p onto
  have d : finrank K l.range ≤ finrank K A := LinearMap.finrank_le_finrank_of_surjective onto
  let y : l.range := ⟨x,1,one_smul A x⟩
  have yne : y ≠ 0 := fun e => nx (congrArg Subtype.val e)
  obtain ⟨W,a,m,k,t,q,j,fw,dw,hw,ij,qy⟩ := piece K A (finrank K A) l.range d y yne
  obtain ⟨Z,az,mz,kz,tz,f,_,fz,_,_,_,non,_,b⟩ :=
    move W (l.range.subtype.comp j) (l.range.subtype_injective.comp ij) hw dw (q y) qy
  have eq := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero b)
  have z : f (q y) ∈ LinearMap.range (f.restrictScalars K) := ⟨_,rfl⟩
  rw [eq] at z
  exact non z

lemma start (h : passes K A) (hi : indiv A M) (bad : ¬distr A M) :
    moves K A M (finrank K A) := by
  intro X _ _ _ _ _ j ij _ dx x nx
  have ns : nonsplit j := by
    rintro ⟨g,hg⟩
    have ej : ∀ y, g (j y)=y := fun y => DFunLike.congr_fun hg y
    have jj : (j.comp g).comp (j.comp g) = j.comp g := by
      ext y
      simp [ej]
    rcases projIff.mpr hi (j.comp g) jj with h0|h1
    · apply nx
      apply ij
      have he := DFunLike.congr_fun h0 (j x)
      simpa [ej] using he
    · have surj : Function.Surjective (j.restrictScalars K) := fun y => ⟨g y,DFunLike.congr_fun h1 y⟩
      have modF := Module.Finite.of_surjective _ surj
      have dm := LinearMap.finrank_le_finrank_of_surjective surj
      exact bad (h M (dm.trans (dx.trans (Nat.le_add_right _ _))) hi)
  obtain ⟨Y,u,eq,fy,dy,bu⟩ := smallWitness K j ns dx
  have ne : u x ≠ 0 := by
    intro h0
    apply nx
    apply ij
    rw [← eq,h0,map_zero];rfl
  obtain ⟨Z,az,mz,kz,tz,q,l,fz,dz,hz,il,non⟩ := piece K A _ Y dy (u x) ne
  have sz := smallDistr K (h Z dz hz)
  exact ⟨Z,az,mz,kz,tz,q.comp u,Y.subtype.comp l,fz,Y.subtype_injective.comp il,hz,
    sz,non,noncomp bu q,(LinearMap.finrank_range_le ((q.comp u).restrictScalars K)).trans dx⟩

lemma allModules (h : passes K A) (hi : indiv A M) : distr A M := by
  by_contra hn
  have zero := toZero _ (start h hi hn)
  apply hn
  apply splitIff.mpr
  intro x y
  have z (w : M) : w=0 := by_contra fun ne => imposs zero w ne
  exact ⟨0,0,0,by simp,by simp [z x,z y]⟩

end
end OMA.S_mo_412326

namespace OMA.S_mo_412326
open Module
noncomputable section
variable {A K X Y : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module A X] [Module K X] [IsScalarTower K A X]
    [AddCommGroup Y] [Module K Y]

variable (A) in
abbrev transported (e : X ≃ₗ[K] Y) : Module A Y where
  smul a y := e (a • e.symm y)
  one_smul := by intro y; change e ((1:A) • e.symm y)=y; simp
  mul_smul := by
    intro a b y
    change e ((a*b) • e.symm y) = e (a • e.symm (e (b • e.symm y)))
    simp [mul_smul]
  smul_zero := by
    intro a
    change e (a • e.symm 0)=0
    simp
  smul_add := by
    intro a x y
    change e (a • e.symm (x+y)) = e (a • e.symm x) + e (a • e.symm y)
    simp [smul_add]
  zero_smul := by
    intro y
    change e ((0:A) • e.symm y) = 0
    simp
  add_smul := by
    intro a b y
    change e ((a+b) • e.symm y) = e (a • e.symm y) + e (b • e.symm y)
    simp [add_smul]

lemma proj_equiv [Module A Y] (v : X ≃ₗ[A] Y) (h : indiv A X) : noProjector A Y := by
  intro f hf
  let p := v.symm.toLinearMap.comp (f.comp v.toLinearMap)
  have eval (x) : f (f x) = f x := DFunLike.congr_fun hf x
  have r : p.comp p = p := by ext; simp [p,eval]
  rcases projIff.mpr h p r with h0|h1
  · left
    ext y
    have e := congrArg v (DFunLike.congr_fun h0 (v.symm y))
    simpa [p] using e
  · right
    ext y
    have e := congrArg v (DFunLike.congr_fun h1 (v.symm y))
    simpa [p] using e

lemma split_equiv [Module A Y] (v : X ≃ₗ[A] Y) (h : splitting A Y) : splitting A X := by
  intro x y
  obtain ⟨a,b,c,u,w⟩ := h (v x) (v y)
  exact ⟨a,b,c,v.injective (by simpa only [map_smul,map_add] using u),
    v.injective (by simpa only [map_smul,map_add] using w)⟩

end
end OMA.S_mo_412326

open OMA.S_mo_412326 Module

theorem OMA.solution : type_of% @OMA.S_mo_412326.main := by
  intro K A _ _ _ _
  constructor
  · intro h n _ _ _ np
    exact splitIff.mp (h _ (projIff.mp np))
  · intro h M _ _ _ _ hi
    apply allModules (K:=K) _ hi
    intro X _ _ _ _ _ le ind
    let n := finrank K X
    let e : X ≃ₗ[K] (Fin n → K) := (Module.finBasis K X).equivFun
    let mA : Module A (Fin n → K) := transported A e
    have sA : IsScalarTower K A (Fin n → K) := by
      apply IsScalarTower.of_algebraMap_smul
      intro r y
      change e ((algebraMap K A r) • e.symm y) = r • y
      rw [IsScalarTower.algebraMap_smul,map_smul,e.apply_symm_apply]
    let v : X ≃ₗ[A] (Fin n → K) :=
      { toFun := e, invFun := e.symm
        left_inv := e.symm_apply_apply
        right_inv := e.apply_symm_apply
        map_add' := e.map_add
        map_smul' := by
          intro r x
          change e (r • x) = e (r • e.symm (e x))
          rw [e.symm_apply_apply] }
    exact splitIff.mpr (split_equiv v (h n le (proj_equiv v ind)))
