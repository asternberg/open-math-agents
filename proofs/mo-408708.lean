import OMAStatements.S_mo_408708

namespace OMA.S_mo_408708
noncomputable section
open Set Topology Filter TopologicalSpace
open scoped ContDiff Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Set E} {f : E → E}
/- Adapted from the jet compactness method of @asternberg, MO 221463
   https://github.com/lefttosolve2/open-math-agents/pull/286549 .
   Here the domain is open and the values are pinned only on a dense set. -/
def jets (f : E → E) : Table E
  | 0 => f
  | j+1 => fderiv ℝ (jets f j)
lemma nec (o : IsOpen W) (smooth : ContDiffOn ℝ ∞ f W) : test W f := by
  have s (j : ℕ) : ContDiffOn ℝ ∞ (jets f j) W := by
    induction j with
    | zero => exact smooth
    | succ j ih => exact ((contDiffOn_infty_iff_fderiv_of_isOpen o).mp ih).2
  have small (j : ℕ) (x : E) (ε : ℝ) : ∃ d : ℝ, 0 < d ∧
      ∀ y, x ∈ W → y ∈ W → 0 < ε → dist y x < d →
        ‖jets f j y - jets f j x - app (jets f (j+1) x) (y-x)‖ ≤ ε*‖y-x‖ := by
    by_cases h : x ∈ W ∧ 0 < ε
    · have df := (((contDiffOn_infty_iff_fderiv_of_isOpen o).mp (s j)).1.differentiableAt
        (o.mem_nhds h.1)).hasFDerivAt
      obtain ⟨d,hd,l⟩ := Metric.mem_nhds_iff.mp
        (Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp df) h.2)
      exact ⟨d,hd,fun y _ _ _ hy => l (show y ∈ Metric.ball x d from hy)⟩
    · exact ⟨1,one_pos,fun _ hx _ he => (h ⟨hx,he⟩).elim⟩
  choose r hr cr using small
  obtain ⟨S,cs,ds⟩ := TopologicalSpace.exists_countable_dense E
  refine ⟨S ∩ W,fun j x => ‖jets f j x‖,r,cs.mono inter_subset_left,inter_subset_right,?_,hr,?_⟩
  · intro x hx
    apply mem_closure_iff.mpr
    intro O ho xo
    obtain ⟨y,⟨yo,yw⟩,ys⟩ := mem_closure_iff.mp (ds x) (O ∩ W) (ho.inter o) ⟨xo,hx⟩
    exact ⟨y,yo,ys,yw⟩
  · refine fun _ => ⟨jets f,fun _ _ => le_rfl,?_⟩
    rintro (x | ⟨j,x,y,ε⟩) _
    · exact fun _ => rfl
    · exact cr j x ε y

lemma cond {A : Type} [TopologicalSpace A] {P : Prop} {Q : A → Prop}
    (h : IsClosed {a | Q a}) : IsClosed {a | P → Q a} := by
  by_cases hp : P <;> simp [hp,h]

lemma recover (o : IsOpen W) (cl : IsClosed {p : E × E | p.1 ∈ W ∧ p.2 = f p.1})
    (h : test W f) : ContDiffOn ℝ ∞ f W := by
  obtain ⟨S,B,r,_,sw,ws,rp,fin⟩ := h
  let K : Set (Table E) := univ.pi fun j => univ.pi fun x => Metric.closedBall 0 (B j x)
  have kc : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_closedBall _ _
  let T (q : Task E) := {a : Table E | read W S f r a q}
  have tc (q : Task E) : IsClosed (T q) := by
    cases q with
    | pin x =>
      simp only [T,read]
      apply cond;apply isClosed_eq <;> fun_prop
    | bound j x y ε =>
      simp only [T,read,app]
      apply cond;apply cond;apply cond;apply cond;apply isClosed_le <;> fun_prop
  have all (F : Finset (Task E)) : (K ∩ ⋂ q ∈ F, T q).Nonempty := by
    obtain ⟨a,b,v⟩ := fin F
    refine ⟨a,fun j _ x _ => ?_,mem_iInter₂.mpr v⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact b j x
  obtain ⟨a,_,v⟩ := kc.inter_iInter_nonempty T tc all
  have ev (q : Task E) := show read W S f r a q from mem_iInter.mp v q
  have d (j : ℕ) (x : E) (hx : x ∈ W) : HasFDerivAt (a j)
      (show E →L[ℝ] Jet E j from a (j+1) x) x := by
    apply hasFDerivAt_iff_isLittleO.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro ε he
    filter_upwards [o.mem_nhds hx,Metric.ball_mem_nhds x (rp j x ε)] with y hy hxy
    exact ev (.bound j x y ε) hx hy he hxy
  have smooth (m : ℕ) : ∀ j, ContDiffOn ℝ (m : ℕ∞ω) (a j) W := by
    induction m with
    | zero =>
      intro j
      rw [Nat.cast_zero,contDiffOn_zero]
      exact fun x hx => (d j x hx).continuousAt.continuousWithinAt
    | succ m ih =>
      intro j
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen o]
      exact ⟨fun x hx => (d j x hx).differentiableAt.differentiableWithinAt,by simp,
        (show ContDiffOn ℝ (m:ℕ∞ω) (show E → E →L[ℝ] Jet E j from a (j+1)) W from ih (j+1)).congr
          (fun x hx => (d j x hx).fderiv)⟩
  let g : E → E := a 0
  have sg : ContDiffOn ℝ ∞ g W := contDiffOn_infty.mpr fun m => smooth m 0
  apply sg.congr
  intro x hx
  have c : ContinuousWithinAt (fun y => (y,g y)) S x :=
    continuousWithinAt_id.prodMk_nhds ((sg.continuousOn x hx).mono sw)
  have sub : (fun y => (y,g y)) '' S ⊆ {p : E × E | p.1 ∈ W ∧ p.2 = f p.1} := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨sw hy,ev (.pin y) hy⟩
  exact ((closure_minimal sub cl) (c.mem_closure_image (ws hx))).2.symm
end
end OMA.S_mo_408708

namespace OMA.S_mo_408708
noncomputable section
open Set Topology Filter TopologicalSpace
open scoped ContDiff Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P I : Type} {e : I → E → P} {d : I → P → E} {L : Set (Set P)} {tr conn : Bool}

lemma direct (h : realization E L tr conn) : raw E L tr conn := by
  obtain ⟨t,I,e,d,sep,sc,c,b,o,f⟩ := h
  have glue (s : Set P) (hs : gluedOpen e s) : IsOpen s := by
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨a,_,cover⟩ := b.2.1
    obtain ⟨i,_,z,rfl⟩ := cover x
    exact ⟨e i '' (e i ⁻¹' s),image_preimage_subset _ _,(o i).isOpenMap _ (hs i),mem_image_of_mem _ hx⟩
  refine ⟨I,e,d,b,?_,?_⟩
  · intro co s r hs hr sub ns nr
    exact ((c co) s r (glue s hs) (glue r hr) sub (by simpa) (by simpa)).mono inter_subset_right
  intro i j
  have ow : IsOpen (overlap e i j) :=
    ((o j).isOpenMap.isOpen_range).preimage (o i).continuous
  exact ⟨ow,isClosed_eq ((o i).continuous.comp continuous_fst)
    ((o j).continuous.comp continuous_snd),nec ow (f i j)⟩

abbrev glued (e : I → E → P) : TopologicalSpace P where
  IsOpen := gluedOpen e
  isOpen_univ := fun i => by simp
  isOpen_inter := fun s t a b i => (a i).inter (b i)
  isOpen_sUnion := by
    intro F h i
    rw [preimage_sUnion]
    exact isOpen_biUnion fun s hs => h s hs i

lemma reverseAtlas (h : raw E L tr conn) : realization E L tr conn := by
  obtain ⟨I,e,d,b,co,t⟩ := h
  have sm (i j : I) : ContDiffOn ℝ ∞ (d j ∘ e i) (overlap e i j) := by
    apply recover (t i j).1 _ (t i j).2.2
    have eq : {p : E × E | p.1 ∈ overlap e i j ∧ p.2 = (d j ∘ e i) p.1} =
        {p : E × E | e i p.1 = e j p.2} := by
      ext ⟨x,y⟩
      change (e i x ∈ range (e j) ∧ y = d j (e i x)) ↔ e i x = e j y
      constructor
      · rintro ⟨⟨z,hz⟩,rfl⟩
        rw [←hz,b.1 j z]
      · intro he
        exact ⟨⟨y,he.symm⟩,by rw [he,b.1 j y]⟩
    rw [eq]
    exact (t i j).2.1
  let tp := glued e
  have op (j : I) : IsOpenEmbedding (e j) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_def.mpr fun s hs => hs j) (b.1 j).injective ?_
    intro s hs i
    have eq : e i ⁻¹' (e j '' s) = overlap e i j ∩ (d j ∘ e i) ⁻¹' s := by
      ext x
      change (∃ y ∈ s, e j y = e i x) ↔ (e i x ∈ range (e j) ∧ d j (e i x) ∈ s)
      constructor
      · rintro ⟨y,hy,he⟩
        exact ⟨⟨y,he⟩,by rwa [←he,b.1 j y]⟩
      · rintro ⟨⟨z,hz⟩,h⟩
        exact ⟨z,by rwa [←hz,b.1 j z] at h,hz⟩
    rw [eq]
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,hy⟩
    have m := (t i j).1.mem_nhds hx
    exact inter_mem m (((sm i j).continuousOn.continuousAt m) (hs.mem_nhds hy))
  obtain ⟨c,cc,cv⟩ := b.2.1
  refine ⟨tp,I,e,d,?_,?_,?_,b,op,sm⟩
  · apply (t2Space_iff P).mpr
    intro x y ne
    obtain ⟨i,_,u,rfl⟩ := cv x
    obtain ⟨j,_,v,rfl⟩ := cv y
    obtain ⟨A,B,a,r,au,bv,z⟩ := isOpen_prod_iff.mp (t i j).2.1.isOpen_compl u v ne
    refine ⟨e i '' A,e j '' B,(op i).isOpenMap _ a,(op j).isOpenMap _ r,
      mem_image_of_mem _ au,mem_image_of_mem _ bv,Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact z (show (x,y) ∈ A ×ˢ B from ⟨hx,hy⟩) eq.symm
  · have : Countable c := cc
    have : ∀ i : c, SecondCountableTopology (range (e i.val)) :=
      fun i => (op i.val).toIsEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
    apply secondCountableTopology_of_countable_cover (U:=fun i : c => range (e i.val))
      (fun i => (op i.val).isOpenMap.isOpen_range)
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi,hx⟩ := cv x
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩
  · intro h s r os or' sub ns nr
    obtain ⟨x,hx,hr⟩ := co h s r os or' sub (ns.mono inter_subset_right) (nr.mono inter_subset_right)
    exact ⟨x,mem_univ _,hx,hr⟩
end
end OMA.S_mo_408708
open OMA.S_mo_408708
theorem OMA.solution : type_of% @OMA.S_mo_408708.main := by
  intro P E _ _ _ L tr conn
  exact ⟨direct,reverseAtlas⟩
