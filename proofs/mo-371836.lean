import OMAStatements.S_mo_371836

namespace OMA.S_mo_371836
open Topology Set
variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U : I → Set X} {V : I → Set Y} {L : Set (Finset I)}

lemma touch (u : system U L) (i j : I) :
    IsPreconnected (U i ∪ U j) ↔ (U i ∩ U j).Nonempty := by
  constructor
  · intro c
    obtain ⟨x,_,h⟩ := c _ _ (u.1 i).1 (u.1 j).1 (Subset.refl _)
      ((u.1 i).2.1.mono fun _ hx => ⟨Or.inl hx,hx⟩)
      ((u.1 j).2.1.mono fun _ hx => ⟨Or.inr hx,hx⟩)
    exact ⟨x,h⟩
  · rintro ⟨x,hx,hj⟩
    exact IsPreconnected.union x hx hj (u.1 i).2.2 (u.1 j).2.2

def fits (U : I → Set X) (V : I → Set Y) (x : X) (y : Y) : Prop :=
  ∀ i, x ∈ U i → y ∈ closure (V i)

lemma imagePoint [CompactSpace Y] (u : system U L) (v : system V L)
    (t : ∀ i j, (U i ∩ U j).Nonempty ↔ (V i ∩ V j).Nonempty) (x : X) :
    ∃ y, fits U V x y := by
  let D := {i // x ∈ U i}
  have : Nonempty D := by
    obtain ⟨i,hx,_⟩ := u.2.1 x univ (mem_univ _) isOpen_univ
    exact ⟨⟨i,hx⟩⟩
  have mono (i j : I) (s : U i ⊆ U j) : closure (V i) ⊆ closure (V j) := by
    apply closure_minimal _ isClosed_closure
    intro y hy
    apply mem_closure_iff.mpr
    intro O oo yo
    obtain ⟨l,yl,lo⟩ := v.2.1 y O yo oo
    have h := (t l i).mpr ⟨y,yl,hy⟩
    exact ((t l j).mp (h.mono (inter_subset_inter (Subset.refl _) s))).mono
      (inter_subset_inter lo (Subset.refl _))
  have d : Directed (· ⊇ ·) (fun i : D => closure (V i.val)) := by
    intro i j
    obtain ⟨k,hk,s⟩ := u.2.1 x (U i.val ∩ U j.val) ⟨i.property,j.property⟩
      ((u.1 i.val).1.inter (u.1 j.val).1)
    exact ⟨⟨k,hk⟩,mono _ _ (s.trans inter_subset_left),mono _ _ (s.trans inter_subset_right)⟩
  obtain ⟨y,h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    _ d (fun i => (v.1 i.val).2.1.mono subset_closure)
    (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  exact ⟨y,fun i hi => mem_iInter.mp h (⟨i,hi⟩ : D)⟩

lemma symmFit (u : system U L) (v : system V L)
    (t : ∀ i j, (U i ∩ U j).Nonempty ↔ (V i ∩ V j).Nonempty)
    {x : X} {y : Y} (h : fits U V x y) : fits V U y x := by
  intro i hi
  apply mem_closure_iff.mpr
  intro O oo xo
  obtain ⟨k,xk,s⟩ := u.2.1 x O xo oo
  have z := mem_closure_iff.mp (h k xk) (V i) (v.1 i).1 hi
  obtain ⟨a,ai,ak⟩ := (t i k).mpr z
  exact ⟨a,s ak,ai⟩

lemma only (u : system U L) (v : system V L) {x : X} {y z : Y}
    (h : fits U V x y) (g : fits U V x z) : y = z := by
  by_contra ne
  obtain ⟨s,hs,e⟩ := v.2.2.2 y z ne
  obtain ⟨i,hi,hx⟩ := u.2.2.1 s hs x
  exact e i hi (h i hx) (g i hx)

lemma cont [CompactSpace Y] (u : system U L) (v : system V L)
    {f : X → Y} (h : ∀ x, fits U V x (f x)) : Continuous f := by
  refine continuous_iff_isClosed.mpr fun K hk => ?_
  let D (i : I) : Set (X × Y) := (Prod.fst ⁻¹' U i)ᶜ ∪ Prod.snd ⁻¹' closure (V i)
  have hd (i : I) : IsClosed (D i) :=
    ((u.1 i).1.preimage continuous_fst).isClosed_compl.union (isClosed_closure.preimage continuous_snd)
  have eq : f ⁻¹' K = Prod.fst '' ((Prod.snd ⁻¹' K) ∩ ⋂ i, D i) := by
    ext x
    constructor
    · intro hx
      refine ⟨(x,f x),⟨hx,mem_iInter.mpr fun i => ?_⟩,rfl⟩
      by_cases a : x ∈ U i
      · exact Or.inr (h x i a)
      · exact Or.inl a
    · rintro ⟨⟨x,y⟩,⟨hy,e⟩,rfl⟩
      have m : fits U V x y := fun i hi => (mem_iInter.mp e i).resolve_left (not_not.mpr hi)
      change f x ∈ K
      rwa [only u v (h x) m]
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ ((hk.preimage continuous_snd).inter (isClosed_iInter hd))

lemma recover [CompactSpace X] [CompactSpace Y] (s : signatureMatch X Y) :
    Nonempty (X ≃ₜ Y) := by
  obtain ⟨I,A,B,l,u,v,e⟩ := s
  have t (i j : I) := (touch u i j).symm.trans ((e i j).trans (touch v i j))
  have r (i j : I) := (t i j).symm
  choose f hf using imagePoint u v t
  choose g hg using imagePoint v u r
  exact ⟨⟨⟨f,g,fun x => only v u (hg _) (symmFit u v t (hf x)),
    fun y => only u v (hf _) (symmFit v u r (hg y))⟩,cont u v hf,cont v u hg⟩⟩
end OMA.S_mo_371836

namespace OMA.S_mo_371836
open Topology Set Metric Filter
variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {U : I → Set X} {L : Set (Finset I)}

lemma component [T2Space X] [CWComplex (univ : Set X)]
    {O : Set X} (h : IsOpen O) (x : X) :
    IsOpen (connectedComponentIn O x) := by
  let S := connectedComponentIn O x
  apply isClosed_compl_iff.mp
  apply CWComplex.closed' (C:=univ) _ (subset_univ _)
  intro n i
  let D : Set (Fin n → ℝ) := closedBall 0 1
  let f := ⇑(_root_.Topology.CWComplex.map (C:=(univ : Set X)) n i)
  have cf : ContinuousOn f D := _root_.Topology.CWComplex.continuousOn n i
  have cl : IsClosed (D ∩ f ⁻¹' Sᶜ) := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    by_cases zd : z ∈ D
    · have zy : f z ∈ S := by by_contra hn; exact hz ⟨zd,hn⟩
      have zo : f z ∈ O := connectedComponentIn_subset O x zy
      obtain ⟨r,hr,sub⟩ := Metric.mem_nhdsWithin_iff.mp ((cf z zd) (h.mem_nhds zo))
      have c : IsPreconnected (f '' (ball z r ∩ D)) :=
        ((convex_ball z r).inter (convex_closedBall 0 1)).isPreconnected.image f
          (cf.mono inter_subset_right)
      have ss : f '' (ball z r ∩ D) ⊆ S := by
        unfold S
        rw [connectedComponentIn_eq zy]
        exact c.subset_connectedComponentIn
          (mem_image_of_mem f ⟨mem_ball_self hr,zd⟩) (image_subset_iff.mpr sub)
      exact mem_of_superset (ball_mem_nhds z hr) (fun a ha bad =>
        bad.2 (ss (mem_image_of_mem f ⟨ha,bad.1⟩)))
    · exact mem_of_superset (isClosed_closedBall.isOpen_compl.mem_nhds zd)
        (fun a ha bad => ha bad.1)
  have k : IsCompact (D ∩ f ⁻¹' Sᶜ) :=
    (isCompact_closedBall _ _).of_isClosed_subset cl inter_subset_left
  have hc := (k.image_of_continuousOn (cf.mono inter_subset_left)).isClosed
  change IsClosed (Sᶜ ∩ f '' D)
  rw [inter_comm,←image_inter_preimage]
  exact hc

lemma makeSystem (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [CWComplex (univ : Set Y)] : ∃ I : Type, ∃ V : I → Set Y, ∃ L, system V L := by
  classical
  let J := {s : Set Y // IsOpen s ∧ IsConnected s}
  let W : J → Set Y := Subtype.val
  let T : Set (Finset J) := {s | ∀ y, ∃ j ∈ s, y ∈ W j}
  have basis (y : Y) (O : Set Y) (yo : y ∈ O) (h : IsOpen O) :
      ∃ j, y ∈ W j ∧ W j ⊆ O := by
    have mem := mem_connectedComponentIn yo
    exact ⟨⟨_,component h y,⟨y,mem⟩,isPreconnected_connectedComponentIn⟩,
      mem,connectedComponentIn_subset _ _⟩
  refine ⟨J,W,T,fun j => j.property,basis,fun _ hs => hs,?_⟩
  intro x y ne
  let A : Set J := {j | x ∈ closure (W j) → y ∉ closure (W j)}
  have cv : (univ : Set Y) ⊆ ⋃ j ∈ A, W j := by
    intro z _
    obtain ⟨w,zw,or⟩ : ∃ w, z ≠ w ∧ (w=x ∨ w=y) := by
      by_cases e : z=x
      · exact ⟨y,e ▸ ne,Or.inr rfl⟩
      · exact ⟨x,e,Or.inl rfl⟩
    obtain ⟨R,S,o,p,zr,ws,dis⟩ := t2_separation zw
    obtain ⟨j,zj,jr⟩ := basis z R zr o
    have c : w ∉ closure (W j) := fun h => by
      obtain ⟨a,as',aj⟩ := mem_closure_iff.mp h S p ws
      exact Set.disjoint_left.mp dis (jr aj) as'
    refine mem_iUnion₂.mpr ⟨j,?_,zj⟩
    intro h₁ h₂
    rcases or with rfl|rfl
    · exact c h₁
    · exact c h₂
  obtain ⟨s,hs,ft,sub⟩ := isCompact_univ.elim_finite_subcover_image
    (c:=W) (fun i _ => i.property.1) cv
  refine ⟨ft.toFinset,?_,fun j hj => hs (ft.mem_toFinset.mp hj)⟩
  intro z
  obtain ⟨j,hj,zj⟩ := mem_iUnion₂.mp (sub (mem_univ z))
  exact ⟨j,ft.mem_toFinset.mpr hj,zj⟩

lemma pull (u : system U L) (h : X ≃ₜ Y) :
    system (fun i => h '' U i) L := by
  refine ⟨fun i => ⟨h.isOpenMap _ (u.1 i).1,(u.1 i).2.image _ h.continuous.continuousOn⟩,?_,?_,?_⟩
  · intro y O yo op
    obtain ⟨x,rfl⟩ := h.surjective y
    obtain ⟨i,xi,sub⟩ := u.2.1 x _ (show x ∈ h ⁻¹' O from yo) (op.preimage h.continuous)
    exact ⟨i,mem_image_of_mem h xi,image_subset_iff.mpr sub⟩
  · intro s hs y
    obtain ⟨x,rfl⟩ := h.surjective y
    obtain ⟨i,hi,xi⟩ := u.2.2.1 s hs x
    exact ⟨i,hi,mem_image_of_mem h xi⟩
  · intro y z ne
    obtain ⟨x,rfl⟩ := h.surjective y
    obtain ⟨w,rfl⟩ := h.surjective z
    obtain ⟨s,hs,d⟩ := u.2.2.2 x w (fun e => ne (congrArg h e))
    refine ⟨s,hs,fun i hi => ?_⟩
    rw [←h.image_closure,h.injective.mem_set_image,h.injective.mem_set_image]
    exact d i hi
end OMA.S_mo_371836
open OMA.S_mo_371836
theorem OMA.solution : type_of% @OMA.S_mo_371836.main := by
  intro X Y _ _ _ _ _ _ _
  refine ⟨?_,recover⟩
  rintro ⟨h⟩
  obtain ⟨I,V,L,v⟩ := makeSystem Y
  let U := fun i => h.symm '' V i
  have u : system U L := pull v h.symm
  refine ⟨I,U,V,L,u,v,fun i j => ?_⟩
  rw [touch u,touch v]
  unfold U
  rw [←Set.image_inter h.symm.injective, Set.image_nonempty]
