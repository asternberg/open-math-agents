import OMAStatements.S_mo_374489

namespace OMA.S_mo_374489
open Set Topology Filter TopologicalSpace
variable {X Y I J : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U : I → Set X} {V : J → Set Y} {R : I → J → Prop} {S : J → I → Prop}

lemma fine (u : charts U) {x : X} {O : Set X} (h : x ∈ O) (o : IsOpen O) :
    ∃ i, x ∈ U i ∧ closure (U i) ⊆ O := by
  obtain ⟨i,a,b⟩ := u.2 {x} O (singleton_nonempty _) isCompact_singleton o (singleton_subset_iff.mpr h)
  exact ⟨i,a rfl,b⟩

def carries (U : I → Set X) (V : J → Set Y) (R : I → J → Prop) (f : X → Y) : Prop :=
  ∀ x i j, x ∈ U i → R i j → f x ∈ V j

lemma transfer (u : charts U) (v : charts V)
    (a : ∀ i k, graph U i k ↔ ∃ j, R i j ∧ S j k)
    (b : ∀ j l, graph V j l ↔ ∃ i, S j i ∧ R i l) : ∃ f, carries U V R f := by
  classical
  suffices ∀ x, ∃ y, ∀ i j, x ∈ U i → R i j → y ∈ V j by
    choose f hf using this
    exact ⟨f,hf⟩
  intro x
  let D := {j : J // ∃ i, x ∈ U i ∧ R i j}
  have shrink (i : I) (hi : x ∈ U i) : ∃ k : D, S k.val i := by
    obtain ⟨l,hl,e⟩ := fine u hi (u.1 i).1
    obtain ⟨k,r,s⟩ := (a l i).mp e
    exact ⟨⟨k,l,hl,r⟩,s⟩
  have : Nonempty D := by
    obtain ⟨i,hi,_⟩ := fine u (mem_univ x) isOpen_univ
    exact ⟨(shrink i hi).choose⟩
  have cross {k j : J} {l i : I} (sk : S k l) (e : graph U l i) (r : R i j) :
      closure (V k) ⊆ closure (V j) := by
    obtain ⟨m,rm,sm⟩ := (a l i).mp e
    have e₁ : closure (V k) ⊆ V m := (b k m).mpr ⟨l,sk,rm⟩
    have e₂ : closure (V m) ⊆ V j := (b m j).mpr ⟨i,sm,r⟩
    exact e₁.trans (subset_closure.trans (e₂.trans subset_closure))
  have dir : Directed (· ⊇ ·) (fun j : D => closure (V j.val)) := by
    intro j n
    obtain ⟨i,hi,ri⟩ := j.property
    obtain ⟨m,hm,rm⟩ := n.property
    obtain ⟨l,hl,e⟩ := fine u (show x ∈ U i ∩ U m from ⟨hi,hm⟩) ((u.1 i).1.inter (u.1 m).1)
    obtain ⟨k,sk⟩ := shrink l hl
    exact ⟨k,cross sk (e.trans inter_subset_left) ri,cross sk (e.trans inter_subset_right) rm⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    _ dir (fun j => (v.1 j.val).2.1.mono subset_closure)
    (fun j => (v.1 j.val).2.2) (fun _ => isClosed_closure)
  refine ⟨y,fun i j hi rij => ?_⟩
  obtain ⟨k,sk⟩ := shrink i hi
  exact ((b k.val j).mpr ⟨i,sk,rij⟩) (mem_iInter.mp hy k)

omit [TopologicalSpace Y] in
lemma back [T2Space X] (u : charts U) (a : ∀ i k, graph U i k ↔ ∃ j, R i j ∧ S j k)
    {f : X → Y} {g : Y → X} (p : carries U V R f) (q : carries V U S g) :
    Function.LeftInverse g f := by
  intro x
  by_contra hn
  obtain ⟨i,hx,h⟩ := fine u (show x ∈ ({g (f x)} : Set X)ᶜ from Ne.symm hn)
    isClosed_singleton.isOpen_compl
  obtain ⟨k,hk,e⟩ := fine u hx (u.1 i).1
  obtain ⟨j,r,s⟩ := (a k i).mp e
  exact h (subset_closure (q _ j i (p _ k j hk r) s)) rfl

lemma cont (u : charts U) (v : charts V)
    (b : ∀ j l, graph V j l ↔ ∃ i, S j i ∧ R i l)
    {f : X → Y} {g : Y → X} (p : carries U V R f) (q : carries V U S g)
    (inv : Function.LeftInverse g f) : Continuous f := by
  apply continuous_def.mpr
  intro O ho
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨j,hj,sub⟩ := fine v (show f x ∈ O from hx) ho
  obtain ⟨l,hl,e⟩ := fine v hj (v.1 j).1
  obtain ⟨i,s,r⟩ := (b l j).mp e
  have xi := q _ l i hl s
  rw [inv x] at xi
  exact mem_of_superset ((u.1 i).1.mem_nhds xi) fun z hz => sub (subset_closure (p z i j hz r))

lemma result [T2Space X] [T2Space Y] (u : charts U) (v : charts V)
    (h : move (graph U) (graph V)) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨R,S,a,b⟩ := h
  obtain ⟨f,p⟩ := transfer u v a b
  obtain ⟨g,q⟩ := transfer v u b a
  have gf := back u a p q
  have fg := back v b q p
  exact ⟨⟨⟨f,g,gf,fg⟩,cont u v b p q gf,cont v u a q p fg⟩⟩
end OMA.S_mo_374489

namespace OMA.S_mo_374489
open Set TopologicalSpace
variable {X Y I J : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U : I → Set X} {V : J → Set Y}
lemma build (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] :
    ∃ (I : Type), Countable I ∧ ∃ U : I → Set X, charts U := by
  classical
  let L := countableBasis X
  have hb : IsTopologicalBasis L := isBasis_countableBasis X
  let pool (s : Finset L) : Set X := ⋃ i ∈ s, i.val
  let I := {s : Finset L // (pool s).Nonempty ∧ IsCompact (closure (pool s))}
  refine ⟨I,inferInstance,fun i => pool i.val,fun i => ⟨?_,i.property⟩,?_⟩
  · exact isOpen_iUnion fun j => isOpen_iUnion fun _ => hb.isOpen j.property
  intro K O ne ck op incl
  obtain ⟨W,ow,kw,wo,cw⟩ := exists_open_between_and_isCompact_closure ck op incl
  let B : Set L := {i | i.val ⊆ W}
  have h : K ⊆ ⋃ i ∈ B, i.val := by
    intro x hx
    obtain ⟨U,hu,xu,uw⟩ := hb.exists_subset_of_mem_open (kw hx) ow
    exact mem_iUnion₂.mpr ⟨⟨U,hu⟩,uw,xu⟩
  obtain ⟨t,ht,ft,kt⟩ := ck.elim_finite_subcover_image
    (c:=fun i : L => i.val) (fun i _ => hb.isOpen i.property) h
  let s := ft.toFinset
  have ks : K ⊆ pool s := by simpa only [pool,s,Set.Finite.mem_toFinset] using kt
  have sw : pool s ⊆ W := iUnion₂_subset fun i hi => ht (ft.mem_toFinset.mp hi)
  have cs := closure_mono sw
  exact ⟨⟨s,ne.mono ks,cw.of_isClosed_subset isClosed_closure cs⟩,ks,cs.trans wo⟩

def across (U : I → Set X) (V : J → Set Y) (h : X ≃ₜ Y) (i : I) (j : J) :=
  h '' closure (U i) ⊆ V j

lemma factor (u : charts U) (v : charts V) (h : X ≃ₜ Y) (i k : I) :
    graph U i k ↔ ∃ j, across U V h i j ∧ across V U h.symm j k := by
  constructor
  · intro sub
    obtain ⟨j,a,b⟩ := v.2 (h '' closure (U i)) (h '' U k)
      (((u.1 i).2.1.mono subset_closure).image h)
      ((u.1 i).2.2.image h.continuous) (h.isOpenMap _ (u.1 k).1) (image_mono sub)
    refine ⟨j,a,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := b hy
    simpa using hx
  · rintro ⟨j,a,b⟩ x hx
    have q := b (mem_image_of_mem h.symm (subset_closure (a (mem_image_of_mem h hx))))
    simpa using q
end OMA.S_mo_374489
open OMA.S_mo_374489
theorem OMA.solution : type_of% @OMA.S_mo_374489.main := by
  refine ⟨build,?_⟩
  intro X Y I J _ _ _ _ U V u v
  refine ⟨?_,result u v⟩
  rintro ⟨h⟩
  exact ⟨across U V h, across V U h.symm, factor u v h, factor v u h.symm⟩
