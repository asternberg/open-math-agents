import OMAStatements.S_mo_373547

/-!
# The quotient, finite sampling argument and invariant holomorphic forms

The three integer coordinates of a deck transformation are recovered
continuously from the endpoints of a lifted orbit segment. The remaining
translation is then recovered in the Gaussian integer lattice. This
makes the action proper on compact sets. A fixed box meets every orbit.

For a fixed parameter, compactness controls the norm of an invariant
one-form in a neighborhood of that box. By the Schwarz estimate a
sufficiently fine finite net then determines the whole form. The
lower bounds come from polynomial multiples of a fixed eigen-covector.
-/

namespace OMA.S_mo_373547
open Set
noncomputable section
lemma lam_props : 1 < lam ∧ lam^2 = 3*lam-1 := by
  unfold lam
  have e := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

lemma height_pos : 0 < height := Real.log_pos lam_props.1
lemma width_pos : 0 < width := by unfold width; positivity

lemma gauss_add (p q : ℤ × ℤ) : gauss (p+q) = gauss p + gauss q := by
  simp [gauss]
  ring

lemma gauss_neg (p : ℤ × ℤ) : gauss (-p) = -gauss p := by
  simp [gauss]
  ring

lemma lat_add (p q : Latt) : lattice (p+q) = lattice p + lattice q := by
  ext1 <;> simp [lattice,gauss_add]

lemma lat_neg (p : Latt) : lattice (-p) = -lattice p := by
  ext1 <;> simp [lattice,gauss_neg]

lemma lat_zero : lattice 0 = 0 := by simp [lattice,gauss,Prod.mk_eq_zero]

lemma inj_gauss : Function.Injective gauss := by
  intro x y h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  apply Prod.ext
  · simpa [gauss] using hr
  · simpa [gauss] using hi

lemma lat_inj : Function.Injective lattice := by
  intro x y h
  exact Prod.ext (inj_gauss (congrArg Prod.fst h)) (inj_gauss (congrArg Prod.snd h))

lemma mat_lat (p : Latt) (m : ℤ) : ∃ l : Latt, lattice l = (mat^m) (lattice p) := by
  induction m using Int.induction_on with
  | zero => exact ⟨p,by rw [zpow_zero];rfl⟩
  | succ n ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨(l.1+l.1+l.2,l.1+l.2),?_⟩
    rw [add_comm (n:ℤ) 1,zpow_add,zpow_one,LinearEquiv.mul_apply,← hl]
    change (gauss _,gauss _) = (2*gauss l.1+gauss l.2,gauss l.1+gauss l.2)
    simp only [gauss_add,two_mul]
  | pred n ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨(l.1 + -l.2,l.2+l.2 + -l.1),?_⟩
    rw [sub_eq_add_neg,add_comm (-(n:ℤ)) (-1),zpow_add,zpow_neg_one,LinearEquiv.mul_apply,← hl]
    change (gauss _,gauss _) = (gauss l.1-gauss l.2,2*gauss l.2-gauss l.1)
    simp only [gauss_add,two_mul,gauss_neg,sub_eq_add_neg]

lemma act_zero (p : Orbit) : act 0 p = p := by
  rcases p with ⟨t,z,w,u⟩
  simp [act,step,lat_zero]

lemma composition (a b : Deck) : ∃ c, ∀ p, act c p = act a (act b p) := by
  obtain ⟨l,hl⟩ := mat_lat b.2.2.2 a.2.1
  refine ⟨(a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,l+a.2.2.2),?_⟩
  intro p
  simp only [act,step,lat_add,hl,map_add,zpow_add₀ (show (2:ℂ) ≠ 0 by norm_num),
    zpow_add,LinearEquiv.mul_apply,smul_smul,Int.cast_add]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · dsimp;ring
  · dsimp;abel

lemma act_inverse (g : Deck) :
    ∃ h : Deck, Function.LeftInverse (act h) (act g) ∧ Function.RightInverse (act h) (act g) := by
  obtain ⟨l,hl⟩ := mat_lat g.2.2.2 (-g.2.1)
  refine ⟨(-g.1,-g.2.1,-g.2.2.1,-l),?_,?_⟩
  · rintro ⟨t,z,w,u⟩
    simp only [act,step,Int.cast_neg,map_add,lat_neg,hl,← LinearEquiv.mul_apply,
      ← zpow_add,smul_smul,← zpow_add₀ (by norm_num : (2:ℂ)≠0),neg_add_cancel,
      zpow_zero,one_smul,add_neg_cancel_right]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
    dsimp;ring
  · rintro ⟨t,z,w,u⟩
    simp only [act,step,Int.cast_neg,map_add,lat_neg,hl,map_neg,← LinearEquiv.mul_apply,
      ← zpow_add,smul_smul,← zpow_add₀ (by norm_num : (2:ℂ)≠0),add_neg_cancel,
      zpow_zero,one_smul]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · dsimp;ring
    · change u + -lattice g.2.2.2 + lattice g.2.2.2 = u
      abel

lemma step_in (t : ℂ) (g : Deck) {q : V} (hq : q ∈ Ω) : step t g q ∈ Ω :=
  smul_ne_zero (zpow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0)) hq

lemma act_in (g : Deck) (p : Orbit) (hp : p ∈ total) : act g p ∈ total := step_in _ _ hp

end
end OMA.S_mo_373547

namespace OMA.S_mo_373547
open Set
noncomputable section

lemma isOpenΩ : IsOpen Ω :=
  isOpen_ne_fun continuous_fst continuous_const

lemma isOpenTot : IsOpen total := isOpenΩ.preimage continuous_snd

def Dpart (g : Deck) : V →L[ℂ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := lin g
      map_add' := by
        intro p q
        simp only [lin,Prod.fst_add,Prod.snd_add,smul_add,map_add,Prod.mk_add_mk]
      map_smul' := by
        intro c p
        simp only [lin,Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]
        apply Prod.ext
        · exact smul_comm _ _ _
        · rfl }

lemma fd (t : ℂ) (g : Deck) (q : V) : fderiv ℂ (step t g) q = Dpart g := by
  have h : step t g = fun v => Dpart g v + step t g 0 := by
    funext v
    change step t g v = lin g v + step t g 0
    simp [step,lin,Prod.mk_add_mk,add_assoc]
  rw [h]
  exact (((Dpart g).hasFDerivAt).add_const _).fderiv

lemma act_holo (g : Deck) : Differentiable ℂ (act g) := by
  have u : Differentiable ℂ (fun p : Orbit => (mat^g.2.1) p.2.2.2) :=
    (mat^g.2.1).toContinuousLinearEquiv.differentiable.comp
      (show Differentiable ℂ (fun p : Orbit => p.2.2.2) by fun_prop)
  unfold act step
  fun_prop

lemma act_cont (g : Deck) : Continuous (act g) := (act_holo g).continuous

lemma isConn : IsConnected Ω := by
  have hu : 1 < Module.rank ℝ U := by
    have e : 1 < Module.finrank ℝ U := by simp [U,Module.finrank_prod,Complex.finrank_real_complex]
    rw [← Module.finrank_eq_rank]
    exact_mod_cast e
  have hc := isConnected_compl_singleton_of_one_lt_rank hu (0:U)
  change IsConnected {x : U × ℂ × U | x.1 ≠ 0}
  convert hc.prod (isConnected_univ (α:=ℂ × U)) using 1
  ext x
  simp

end
end OMA.S_mo_373547

namespace OMA.S_mo_373547
open Set Metric
noncomputable section

def bound := 2 + height + width
def box : Set V := closedBall (0:V) bound ∩ {q | 1 ≤ ‖q.1‖}

lemma boxCompact : IsCompact box :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_fst.norm)

lemma boxΩ : box ⊆ Ω := by
  intro x hx h
  have q : 1 ≤ ‖x.1‖ := hx.2
  change x.1=0 at h
  norm_num [h] at q

lemma floorBand (r x : ℝ) (hr : 0 < r) :
    ∃ m : ℤ, |x + m*r| ≤ r := by
  let i := ⌊x/r⌋
  have lo : (i:ℝ)*r ≤ x := (le_div_iff₀ hr).mp (Int.floor_le _)
  have hi : x < ((i:ℝ)+1)*r := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one _)
  refine ⟨-i,?_⟩
  push_cast
  rw [abs_le]; constructor <;> linarith

lemma reduceComplex (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : ℂ) :
    ∃ m n : ℤ, ‖x+(m:ℂ)*a+n*b*Complex.I‖ ≤ a+b := by
  obtain ⟨m,h⟩ := floorBand a x.re ha
  obtain ⟨n,k⟩ := floorBand b x.im hb
  refine ⟨m,n,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  simpa using add_le_add h k

lemma reduceGauss (u : ℂ) : ∃ l, ‖u+gauss l‖ ≤ 2 := by
  obtain ⟨m,n,h⟩ := reduceComplex 1 1 one_pos one_pos u
  refine ⟨(m,n),?_⟩
  norm_num [gauss,← add_assoc] at h ⊢
  exact h

lemma zSize (n : ℤ) (u : U) : ‖(2:ℂ)^n • u‖ = (2:ℝ)^n*‖u‖ := by
  rw [norm_smul,norm_zpow,Complex.norm_ofNat]

lemma boxCover (t : ℂ) {q : V} (hq : q ∈ Ω) : ∃ g, step t g q ∈ box := by
  have hz : 0 < ‖q.1‖ := norm_pos_iff.mpr hq
  obtain ⟨i,lo,hi⟩ := exists_mem_Ico_zpow hz (by norm_num : (1:ℝ)<2)
  let n := -i
  have b : 1 ≤ (2:ℝ)^n * ‖q.1‖ ∧ (2:ℝ)^n * ‖q.1‖ < 2 := by
    have hp : 0 < (2:ℝ)^i := by positivity
    unfold n
    rw [zpow_neg,inv_mul_eq_div,one_le_div hp,div_lt_iff₀ hp,mul_comm (2:ℝ)]
    rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one] at hi
    exact ⟨lo,hi⟩
  obtain ⟨m,k,hw⟩ := reduceComplex height width height_pos width_pos (q.2.1+n*t)
  obtain ⟨l₁,h₁⟩ := reduceGauss ((mat^m) q.2.2).1
  obtain ⟨l₂,h₂⟩ := reduceGauss ((mat^m) q.2.2).2
  refine ⟨(n,m,k,l₁,l₂),?_,?_⟩
  · rw [mem_closedBall,dist_zero_right]
    change max ‖(2:ℂ)^n • q.1‖ (max ‖q.2.1+n*t+(m:ℂ)*height+k*width*Complex.I‖
      (max ‖((mat^m) q.2.2).1 + gauss l₁‖ ‖((mat^m) q.2.2).2 + gauss l₂‖)) ≤ bound
    rw [zSize,max_le_iff,max_le_iff,max_le_iff]
    have h := height_pos
    have h' := width_pos
    unfold bound
    exact ⟨by linarith [b.2],by linarith,by linarith,by linarith⟩
  · change 1 ≤ ‖(2:ℂ)^n • q.1‖
    rw [zSize]
    exact b.1

lemma boxNE : box.Nonempty := by
  obtain ⟨g,h⟩ := boxCover 0 (q:=((1,0),0,0)) (by simp [Ω,Prod.mk_eq_zero])
  exact ⟨_,h⟩

end
end OMA.S_mo_373547

namespace OMA.S_mo_373547
open Set
noncomputable section

/-- Extract the three covering periods from two related points. -/
def iN (a : Orbit × Orbit) : ℝ :=
  (Real.log ‖a.2.2.1‖ - Real.log ‖a.1.2.1‖) / Real.log 2
def gap (a : Orbit × Orbit) : ℂ :=
  a.2.2.2.1-a.1.2.2.1-iN a*a.1.1
def iM (a : Orbit × Orbit) : ℝ := (gap a).re/height
def iH (a : Orbit × Orbit) : ℝ := (gap a).im/width
def iL (m : ℤ) (a : Orbit × Orbit) : U := a.2.2.2.2 - (mat^m) a.1.2.2.2

lemma ivN (x : Orbit) (hx : x ∈ total) (g : Deck) : iN (x,act g x) = g.1 := by
  have hz : 0 < ‖x.2.1‖ := norm_pos_iff.mpr hx
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [iN,act,step,zSize]
  rw [Real.log_mul (by positivity) hz.ne',Real.log_zpow,add_sub_cancel_right,mul_div_cancel_right₀ _ lp.ne']

lemma ivGap (x : Orbit) (hx : x ∈ total) (g : Deck) :
    gap (x,act g x) = (g.2.1:ℂ)*height + (g.2.2.1:ℂ)*width*Complex.I := by
  unfold gap
  rw [ivN x hx]
  simp only [act,step]
  push_cast
  ring

lemma ivM (x : Orbit) (hx : x ∈ total) (g : Deck) : iM (x,act g x) = g.2.1 := by
  rw [iM,ivGap x hx]
  simp [mul_div_cancel_right₀ _ height_pos.ne']

lemma ivH (x : Orbit) (hx : x ∈ total) (g : Deck) : iH (x,act g x) = g.2.2.1 := by
  rw [iH,ivGap x hx]
  simp [mul_div_cancel_right₀ _ width_pos.ne']

lemma ivL (x : Orbit) (g : Deck) : iL g.2.1 (x,act g x) = lattice g.2.2.2 := by
  simp [iL,act,step]

lemma uniqueIndex (x : Orbit) (hx : x ∈ total) {g h : Deck} (e : act g x = act h x) : g=h := by
  have n : g.1 = h.1 := by
    have eq : (g.1:ℝ)=h.1 := by rw [← ivN x hx g,e,ivN x hx]
    exact_mod_cast eq
  have m : g.2.1 = h.2.1 := by
    have eq : (g.2.1:ℝ)=h.2.1 := by rw [← ivM x hx g,e,ivM x hx]
    exact_mod_cast eq
  have k : g.2.2.1 = h.2.2.1 := by
    have eq : (g.2.2.1:ℝ)=h.2.2.1 := by rw [← ivH x hx g,e,ivH x hx]
    exact_mod_cast eq
  refine Prod.ext n (Prod.ext m (Prod.ext k (lat_inj ?_)))
  rw [← ivL x g,m,e,ivL]

lemma iLcont (m : ℤ) : Continuous (iL m) := by
  exact continuous_snd.snd.snd.snd.sub ((mat^m).toContinuousLinearEquiv.continuous.comp
    continuous_fst.snd.snd.snd)

lemma finiteRange {α T : Type} [TopologicalSpace T] {S : Set T} (hs : IsCompact S)
    (f : T → ℝ) (hf : ContinuousOn f S) (a : Set α) (k : α → ℤ)
    (h : ∀ x ∈ a, ∃ p ∈ S, f p = (k x:ℝ)) : (k '' a).Finite := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hf
  obtain ⟨n,hn⟩ := exists_nat_gt C
  refine (Set.finite_Icc (-(n:ℤ)) n).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨p,hp,e⟩ := h x hx
  have b := hC p hp
  rw [e,Real.norm_eq_abs] at b
  have w := abs_le.mp (b.trans hn.le)
  exact ⟨by exact_mod_cast w.1,by exact_mod_cast w.2⟩

lemma finitePair {α β : Type} {S : Set (α × β)}
    (p : (Prod.fst '' S).Finite) (q : (Prod.snd '' S).Finite) : S.Finite :=
  (p.prod q).subset (fun x hx => ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩)
end
end OMA.S_mo_373547

namespace OMA.S_mo_373547
open Set
noncomputable section

lemma gaussFinite {C : Set ℂ} (h : IsCompact C) :
    {l | gauss l ∈ C}.Finite := by
  apply finitePair
  · refine finiteRange h Complex.re Complex.continuous_re.continuousOn _ _ ?_
    exact fun l hl => ⟨gauss l,hl,by simp [gauss]⟩
  · refine finiteRange h Complex.im Complex.continuous_im.continuousOn _ _ ?_
    exact fun l hl => ⟨gauss l,hl,by simp [gauss]⟩

lemma latticeFinite {C : Set U} (h : IsCompact C) :
    {l | lattice l ∈ C}.Finite := by
  apply finitePair
  · apply (gaussFinite (h.image continuous_fst)).subset
    rintro _ ⟨l,hl,rfl⟩
    exact ⟨_,hl,rfl⟩
  · apply (gaussFinite (h.image continuous_snd)).subset
    rintro _ ⟨l,hl,rfl⟩
    exact ⟨_,hl,rfl⟩

def crossing (C : Set Orbit) : Set Deck := {g | ∃ x ∈ C, act g x ∈ C}

lemma finitelyMany {C : Set Orbit} (c : IsCompact C) (h : C ⊆ total) :
    (crossing C).Finite := by
  have cc := c.prod c
  have cn : ContinuousOn iN (C ×ˢ C) := by
    unfold iN
    apply ContinuousOn.div_const
    apply ContinuousOn.sub
    · exact continuous_snd.snd.fst.norm.continuousOn.log
        (fun _ hx => (norm_pos_iff.mpr (h hx.2 : (Prod.snd _ : Orbit).2.1 ≠ 0)).ne')
    · exact continuous_fst.snd.fst.norm.continuousOn.log
        (fun _ hx => (norm_pos_iff.mpr (h hx.1 : (Prod.fst _ : Orbit).2.1 ≠ 0)).ne')
  have cgap : ContinuousOn gap (C ×ˢ C) := by
    exact ((continuous_snd.snd.snd.fst.sub continuous_fst.snd.snd.fst).continuousOn).sub
      ((Complex.continuous_ofReal.comp_continuousOn cn).mul continuous_fst.fst.continuousOn)
  have cm : ContinuousOn iM (C ×ˢ C) := (Complex.continuous_re.comp_continuousOn cgap).div_const _
  have ch : ContinuousOn iH (C ×ˢ C) := (Complex.continuous_im.comp_continuousOn cgap).div_const _
  have test (idx : Deck → ℤ) (v : Orbit × Orbit → ℝ) (cv : ContinuousOn v (C ×ˢ C))
      (eq : ∀ x ∈ total, ∀ g, v (x,act g x) = idx g) : (idx '' crossing C).Finite := by
    refine finiteRange cc v cv _ _ ?_
    rintro g ⟨x,hx,hg⟩
    exact ⟨(x,act g x),⟨hx,hg⟩,eq _ (h hx) _⟩
  have hn := test (fun g => g.1) iN cn ivN
  have hm := test (fun g => g.2.1) iM cm ivM
  have hh := test (fun g => g.2.2.1) iH ch ivH
  have hl : ((fun g : Deck => g.2.2.2) '' crossing C).Finite := by
    have fin := hm.biUnion (t:=fun m => {l | lattice l ∈ iL m '' (C ×ˢ C)})
      (fun m _ => latticeFinite (cc.image (iLcont m)))
    refine fin.subset ?_
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨x,hx,hy⟩ := hg
    exact mem_iUnion₂.mpr ⟨g.2.1,⟨g,⟨x,hx,hy⟩,rfl⟩,(x,act g x),⟨hx,hy⟩,ivL _ _⟩
  apply (hn.prod (hm.prod (hh.prod hl))).subset
  intro g hg
  exact ⟨⟨g,hg,rfl⟩,⟨g,hg,rfl⟩,⟨g,hg,rfl⟩,⟨g,hg,rfl⟩⟩

end
end OMA.S_mo_373547

namespace OMA.S_mo_373547
open Set Topology
noncomputable section

def rel : Setoid total where
  r x y := ∃ g : Deck, act g x.val = y.val
  iseqv := by
    constructor
    · exact fun x => ⟨0,act_zero _⟩
    · rintro x y ⟨g,h⟩
      obtain ⟨v,i,_⟩ := act_inverse g
      exact ⟨v,by rw [← h]; exact i _⟩
    · rintro x y z ⟨a,ha⟩ ⟨b,hb⟩
      obtain ⟨c,hc⟩ := composition b a
      exact ⟨c,by rw [hc,ha,hb]⟩

def cover : total → Quotient rel := Quotient.mk rel
def parameter : Quotient rel → ℂ := Quotient.lift (fun x : total => x.val.1)
  (by
    intro x y e
    obtain ⟨g,h⟩ := e
    have k := congrArg Prod.fst h
    exact k)

def deckMap (g : Deck) (x : total) : total := ⟨act g x.val,act_in g _ x.property⟩

lemma deckCont (g : Deck) : Continuous (deckMap g) :=
  ((act_cont g).comp continuous_subtype_val).subtype_mk _

lemma related (x y : total) : cover x = cover y ↔ ∃ g, act g x.val = y.val :=
  Quotient.eq

lemma coverQ : IsQuotientMap cover := isQuotientMap_quotient_mk'
lemma coverOpen : IsOpenMap cover := by
  intro W h
  apply coverQ.isCoinducing.isOpen_preimage.mp
  have eq : cover ⁻¹' (cover '' W) = ⋃ g, deckMap g ⁻¹' W := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨g,hg⟩ := (related x y).mp e.symm
      exact mem_iUnion.mpr ⟨g,show deckMap g x ∈ W from (Subtype.ext hg : deckMap g x = y).symm ▸ hy⟩
    · intro hx
      obtain ⟨g,hg⟩ := mem_iUnion.mp hx
      exact ⟨deckMap g x,hg,((related _ _).mpr ⟨g,rfl⟩).symm⟩
  rw [eq]
  exact isOpen_iUnion fun g => h.preimage (deckCont g)

def graphSet (s : Set Deck) := {p : total × total | ∃ g ∈ s, act g p.1.val = p.2.val}

lemma graphClosed (s : Set Deck) : IsClosed (graphSet s) := by
  have localTotal : LocallyCompactSpace total := isOpenTot.locallyCompactSpace
  apply (CompactlyCoherentSpace.isClosed_iff _).mpr
  intro K hk
  let C := ((fun x : total × total => x.1.val) '' K) ∪
    ((fun x : total × total => x.2.val) '' K)
  have cc : IsCompact C := (hk.image (continuous_subtype_val.comp continuous_fst)).union
    (hk.image (continuous_subtype_val.comp continuous_snd))
  have hc : C ⊆ total := by
    rintro _ (⟨x,_,rfl⟩|⟨x,_,rfl⟩)
    · exact x.1.property
    · exact x.2.property
  let t := crossing C ∩ s
  have ft : t.Finite := (finitelyMany cc hc).inter_of_left _
  let F := fun g => {z : K | act g z.val.1.val = z.val.2.val}
  have eq : ((↑) : K → total × total) ⁻¹' graphSet s = ⋃ g ∈ t, F g := by
    ext z
    constructor
    · rintro ⟨g,hg,e⟩
      have c1 : z.val.1.val ∈ C := Or.inl ⟨z.val,z.property,rfl⟩
      have c2 : z.val.2.val ∈ C := Or.inr ⟨z.val,z.property,rfl⟩
      exact mem_iUnion₂.mpr ⟨g,⟨⟨_,c1,e.symm ▸ c2⟩,hg⟩,e⟩
    · intro hz
      obtain ⟨g,hg,e⟩ := mem_iUnion₂.mp hz
      exact ⟨g,hg.2,e⟩
  rw [eq]
  exact ft.isClosed_biUnion fun g _ => isClosed_eq
    ((act_cont g).comp (continuous_subtype_val.comp continuous_subtype_val.fst))
    (continuous_subtype_val.comp continuous_subtype_val.snd)

lemma separation : T2Space (Quotient rel) := by
  apply t2_iff_isClosed_diagonal.mpr
  have q : IsQuotientMap (Prod.map cover cover) :=
    (coverOpen.prodMap coverOpen).isQuotientMap
      (coverQ.continuous.prodMap coverQ.continuous)
        (coverQ.surjective.prodMap coverQ.surjective)
  apply (isQuotientMap_iff_isClosed.mp q).2 _ |>.mpr
  have e : Prod.map cover cover ⁻¹' diagonal (Quotient rel) = graphSet univ := by
    ext x
    change cover x.1 = cover x.2 ↔ _
    simp only [related,graphSet,mem_ofPred_eq,mem_univ,true_and]
  rw [e]
  exact graphClosed _

lemma localChart (x : total) : ∃ W, IsOpen W ∧ x ∈ W ∧ InjOn cover W := by
  let C := graphSet {g | g ≠ 0}
  have h : (x,x) ∈ Cᶜ := by
    rintro ⟨g,hg,e⟩
    exact hg (uniqueIndex _ x.property (e.trans (act_zero _).symm))
  obtain ⟨U,V,hu,hv,xu,xv,ok⟩ :=
    isOpen_prod_iff.mp (graphClosed {g | g ≠ 0}).isOpen_compl x x h
  refine ⟨U ∩ V,hu.inter hv,⟨xu,xv⟩,?_⟩
  intro y hy z hz e
  obtain ⟨g,hg⟩ := (related y z).mp e
  by_cases eq : g=0
  · apply Subtype.ext
    rwa [eq,act_zero] at hg
  exact (ok (show (y,z) ∈ U ×ˢ V from ⟨hy.1,hz.2⟩) ⟨g,eq,hg⟩).elim

end
end OMA.S_mo_373547

namespace OMA.S_mo_373547
open Set Topology
noncomputable section

lemma proj_cover (x : total) : parameter (cover x) = x.val.1 := rfl

lemma projProper : IsProperMap parameter := by
  apply isProperMap_iff_isCompact_preimage.mpr
  constructor
  · apply coverQ.continuous_iff.mpr
    exact continuous_subtype_val.fst
  intro C hc
  let K := ((↑) : total → Orbit) ⁻¹' (C ×ˢ box)
  have sub : C ×ˢ box ⊆ total := fun _ hx => boxΩ hx.2
  have im : ((↑) : total → Orbit) '' K = C ×ˢ box := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro h
      exact ⟨⟨x,sub h⟩,h,rfl⟩
  have k : IsCompact K := IsInducing.subtypeVal.isCompact_iff.mpr (by rw [im];exact hc.prod boxCompact)
  have eq : parameter ⁻¹' C = cover '' K := by
    ext z
    constructor
    · obtain ⟨p,rfl⟩ := coverQ.surjective z
      intro h
      obtain ⟨g,hg⟩ := boxCover p.val.1 p.property
      exact ⟨deckMap g p,⟨h,hg⟩,((related p _).mpr ⟨g,rfl⟩).symm⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp.1
  rw [eq]
  exact k.image coverQ.continuous

lemma fibreConnected (t : ℂ) : IsConnected (parameter ⁻¹' {t}) := by
  let f := fun q : Ω => cover ⟨(t,q.val),q.property⟩
  have c : Continuous f :=
    coverQ.continuous.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)
  have eq : parameter ⁻¹' {t} = range f := by
    ext z
    constructor
    · obtain ⟨p,rfl⟩ := coverQ.surjective z
      intro h
      change p.val.1=t at h
      subst t
      exact ⟨⟨p.val.2,p.property⟩,rfl⟩
    · rintro ⟨q,rfl⟩
      exact rfl
  have cOmega : ConnectedSpace Ω := isConnected_iff_connectedSpace.mp isConn
  rw [eq]
  exact isConnected_range c

lemma realFamily : atlas rel parameter :=
  ⟨separation,TopologicalSpace.Quotient.secondCountableTopology coverOpen,isOpenTot,
    coverQ.continuous,coverOpen,coverQ.surjective,localChart,related,
    fun g => ⟨act_holo g,act_inverse g⟩,act_in,proj_cover,projProper,fibreConnected⟩

end
end OMA.S_mo_373547

namespace OMA.S_mo_373547
open Set Metric
noncomputable section

def largeBox : Set V := closedBall (0:V) (bound+1) ∩ {x | 1/2 ≤ ‖x.1‖}

lemma largerCompact : IsCompact largeBox :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_fst.norm)

lemma largerΩ : largeBox ⊆ Ω := by
  intro x hx h
  have a : 1/2 ≤ ‖x.1‖ := hx.2
  change x.1=0 at h
  norm_num [h] at a

lemma boxNH {x : V} (hx : x ∈ box) : closedBall x (1/2) ⊆ largeBox := by
  intro y hy
  have hx0 := mem_closedBall.mp hx.1
  have hxy := mem_closedBall.mp hy
  have he : ‖x.1‖ ≤ ‖y.1‖ + ‖x.1-y.1‖ := by
    rw [norm_sub_rev]
    exact norm_le_norm_add_norm_sub y.1 x.1
  have hk : ‖x.1 - y.1‖ ≤ dist y x := by
    rw [dist_comm,dist_eq_norm]
    exact norm_fst_le (x-y)
  exact ⟨mem_closedBall.mpr (by linarith [dist_triangle y x 0]),by change (1:ℝ)/2 ≤ ‖y.1‖;linarith [show (1:ℝ) ≤ ‖x.1‖ from hx.2]⟩

lemma incBox : box ⊆ largeBox :=
  fun _ h => boxNH h (mem_closedBall_self (by norm_num))

lemma normCompare {t : ℂ} (F : oneForms t) {x : V} (hx : x ∈ Ω) (g : Deck) :
    ‖F.val x‖ ≤ ‖F.val (step t g x)‖ * ‖Dpart g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [← F.property.2.2 g x hx v,fd,mul_assoc]
  exact ((F.val (step t g x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((Dpart g).le_opNorm v) (norm_nonneg _))

lemma supRule (t : ℂ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (F : oneForms t) (r : ℝ), 0 ≤ r →
      (∀ y ∈ box, ‖F.val y‖ ≤ r) → ∀ x ∈ largeBox, ‖F.val x‖ ≤ C*r := by
  let K := {t} ×ˢ largeBox
  have fin : (crossing K).Finite := finitelyMany (isCompact_singleton.prod largerCompact)
    (fun _ h => largerΩ h.2)
  obtain ⟨C,hC⟩ := (fin.image (fun g => ‖Dpart g‖)).bddAbove
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  intro F r hr ub x hx
  obtain ⟨g,hg⟩ := boxCover t (largerΩ hx)
  have gc : g ∈ crossing K := ⟨(t,x),⟨rfl,hx⟩,rfl,incBox hg⟩
  have b : ‖Dpart g‖ ≤ C := hC ⟨g,gc,rfl⟩
  rw [mul_comm]
  exact (normCompare F (largerΩ hx) g).trans
    (mul_le_mul (ub _ hg) (b.trans (le_max_right _ _)) (norm_nonneg _) hr)

lemma vanish_on_box {t : ℂ} (F : oneForms t) (h : ∀ y ∈ box, F.val y = 0) : F = 0 := by
  apply Subtype.ext
  funext x
  change F.val x = 0
  by_cases hx : x ∈ Ω
  · obtain ⟨g,hg⟩ := boxCover t hx
    have v := normCompare F hx g
    simpa [h _ hg] using v
  exact F.property.2.1 _ hx

end
end OMA.S_mo_373547

namespace OMA.S_mo_373547
open Set Metric
noncomputable section

lemma sampling (t : ℂ) (C : ℝ) (hc : 1 ≤ C) (rule :
    ∀ (F : oneForms t) (r : ℝ), 0 ≤ r → (∀ y ∈ box, ‖F.val y‖ ≤ r) →
      ∀ x ∈ largeBox, ‖F.val x‖ ≤ C*r)
    (S : Set V) (hs : S ⊆ box)
    (net : box ⊆ ⋃ x ∈ S, ball x (1/(4*C)))
    (F : oneForms t) (van : ∀ x ∈ S, F.val x = 0) : F = 0 := by
  have cont := (F.property.1.continuousOn.mono boxΩ).norm
  obtain ⟨x,hx,big⟩ := boxCompact.exists_isMaxOn boxNE cont
  have ub (y) (hy : y ∈ box) : ‖F.val y‖ ≤ ‖F.val x‖ := big hy
  apply vanish_on_box
  have zero : ‖F.val x‖ = 0 := by
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (net hx)
    have hc0 : 0 < C := by linarith
    have one : 1/(4*C) ≤ (1:ℝ)/2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hb : ball y (1/2) ⊆ largeBox :=
      ball_subset_closedBall.trans (boxNH (hs hy))
    have map : MapsTo F.val (ball y (1/2)) (closedBall (F.val y) (C*‖F.val x‖)) := by
      intro z hz
      rw [mem_closedBall,van y hy,dist_zero_right]
      exact rule F _ (norm_nonneg _) ub z (hb hz)
    have sch := Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (F.property.1.mono (hb.trans largerΩ)) map
      (show x ∈ ball y (1/2) from ball_subset_ball one hxy)
    rw [van y hy,dist_zero_right] at sch
    have b := sch.trans (mul_le_mul_of_nonneg_left (mem_ball.mp hxy).le
      (show 0 ≤ C*‖F.val x‖/(1/2) by positivity))
    have e : C*‖F.val x‖/(1/2)*(1/(4*C)) = ‖F.val x‖/2 := by field_simp; ring
    linarith [norm_nonneg (F.val x)]
  intro y hy
  exact norm_le_zero_iff.mp ((ub _ hy).trans zero.le)

lemma finiteForms (t : ℂ) : FiniteDimensional ℂ (oneForms t) := by
  obtain ⟨C,hc,rule⟩ := supRule t
  have pc : 0 < C := by linarith
  obtain ⟨S,hs,fin,net⟩ := boxCompact.finite_cover_balls (e:=1/(4*C)) (by positivity)
  let fS := fin.fintype
  let eval : oneForms t →ₗ[ℂ] (S → Covector) :=
    { toFun := fun F y => F.val y.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have cfd : FiniteDimensional ℂ Covector := by infer_instance
  have efd : FiniteDimensional ℂ (S → Covector) := by infer_instance
  refine FiniteDimensional.of_injective eval ?_
  apply (injective_iff_map_eq_zero _).mpr
  intro F h
  exact sampling t C hc rule S hs net F (fun x hx => congrFun h ⟨x,hx⟩)
end
end OMA.S_mo_373547

namespace OMA.S_mo_373547
open Set
noncomputable section

def alpha : U →L[ℂ] ℂ :=
  ((lam:ℂ)-1) • ContinuousLinearMap.fst ℂ ℂ ℂ + ContinuousLinearMap.snd ℂ ℂ ℂ
def vertical : Covector :=
  alpha.comp ((ContinuousLinearMap.snd ℂ ℂ U).comp (ContinuousLinearMap.snd ℂ U (ℂ × U)))

lemma alpha_val (u : U) : alpha u = ((lam:ℂ)-1)*u.1+u.2 := rfl
lemma vertical_val (v : V) : vertical v = alpha v.2.2 := rfl

lemma lambda_ne : (lam:ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (lt_trans zero_lt_one lam_props.1))

lemma eigen (v : U) : alpha (mat v) = lam * alpha v := by
  have e : (lam:ℂ)^2 = 3*lam-1 := by exact_mod_cast lam_props.2
  rw [alpha_val,alpha_val]
  change ((lam:ℂ)-1)*(2*v.1+v.2)+(v.1+v.2)=_
  linear_combination -v.1*e

lemma eigen_all (v : U) (n : ℤ) : alpha ((mat^n) v) = (lam:ℂ)^n * alpha v := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,zpow_zero,one_mul];rfl
  | succ i ih =>
    rw [add_comm (i:ℤ) 1,zpow_add,zpow_one,LinearEquiv.mul_apply,eigen,ih,
      zpow_add₀ lambda_ne,zpow_one,mul_assoc]
  | pred i ih =>
    apply mul_left_cancel₀ lambda_ne
    have e : mat * mat^(-(i:ℤ)-1) = mat^(-(i:ℤ)) := by
      calc
        _ = mat^(1:ℤ) * mat^(-(i:ℤ)-1) := by rw [zpow_one]
        _ = _ := by rw [← zpow_add,show 1+(-(i:ℤ)-1) = -(i:ℤ) by omega]
    rw [← eigen,← LinearEquiv.mul_apply,e,ih,← mul_assoc]
    congr 1
    rw [zpow_sub_one₀ lambda_ne,mul_left_comm (lam:ℂ),mul_inv_cancel₀ lambda_ne,mul_one]

def atHeight (m : ℕ) : ℂ := ((m+1:ℕ) : ℂ) * Real.log 2
def word (m : ℕ) (i : Fin (m+1)) (x : V) : ℂ :=
  x.1.1^i.val * x.1.2^(m+1-i.val) / Complex.exp x.2.1

lemma expShift (m : ℕ) (g : Deck) (w : ℂ) :
    Complex.exp (w + g.1*atHeight m + g.2.1*height + g.2.2.1*width*Complex.I) =
      Complex.exp w * ((2:ℂ)^g.1)^(m+1) * (lam:ℂ)^g.2.1 := by
  have a : Complex.exp (atHeight m) = (2:ℂ)^(m+1) := by
    rw [atHeight, Complex.exp_nat_mul,← Complex.ofReal_exp,Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  have b : Complex.exp (height:ℂ) = (lam:ℂ) := by
    rw [height,← Complex.ofReal_exp, Real.exp_log (lt_trans zero_lt_one lam_props.1)]
  have c : Complex.exp ((width:ℂ)*Complex.I) = 1 := by
    unfold width
    push_cast
    exact Complex.exp_two_pi_mul_I
  have e : ((2:ℂ)^(m+1))^g.1 = ((2:ℂ)^g.1)^(m+1) := by
    rw [← zpow_natCast,← zpow_mul,mul_comm, zpow_mul,zpow_natCast]
  rw [mul_assoc (g.2.2.1:ℂ) (width:ℂ),Complex.exp_add,Complex.exp_int_mul,c,one_zpow,mul_one,
    Complex.exp_add,Complex.exp_int_mul,b,Complex.exp_add,Complex.exp_int_mul,a,e]

lemma wordStep (m : ℕ) (i : Fin (m+1)) (x : V) (g : Deck) :
    word m i (step (atHeight m) g x) * (lam:ℂ)^g.2.1 = word m i x := by
  have l := zpow_ne_zero g.2.1 lambda_ne
  have q := zpow_ne_zero g.1 (by norm_num : (2:ℂ) ≠ 0)
  have e := Complex.exp_ne_zero x.2.1
  simp only [word,step,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow,expShift]
  have p := pow_add ((2:ℂ)^g.1) i.val (m+1-i.val)
  rw [Nat.add_sub_of_le (Nat.le_of_lt i.isLt)] at p
  rw [p]
  field_simp

end
end OMA.S_mo_373547

namespace OMA.S_mo_373547
open Set Polynomial
noncomputable section

def omegaForm (m : ℕ) (i : Fin (m+1)) : oneForms (atHeight m) := by
  refine ⟨(fun x => word m i x • vertical),?_,?_,?_⟩
  · apply Differentiable.differentiableOn
    have h : Differentiable ℂ (word m i) := by
      unfold word
      have u : Differentiable ℂ (fun x : V => x.1.1^i.val * x.1.2^(m+1-i.val)) := by fun_prop
      have v : Differentiable ℂ (fun x : V => Complex.exp x.2.1) := by fun_prop
      simp_rw [div_eq_mul_inv]
      exact u.mul (v.inv (fun _ => Complex.exp_ne_zero _))
    exact h.smul (differentiable_const _)
  · intro x hx
    have hx' : x.1 = 0 := by simpa [Ω] using hx
    have ex : m+1-i.val ≠ 0 := Nat.sub_ne_zero_of_lt i.isLt
    simp [word,hx',ex]
    exact zero_smul ℂ vertical
  · intro g x _ v
    rw [fd]
    change word m i (step _ g x) * vertical (lin g v) = word m i x * vertical v
    rw [vertical_val,vertical_val]
    simp only [lin,eigen_all]
    rw [← mul_assoc,wordStep]

lemma evalWord (m : ℕ) (i : Fin (m+1)) (x : ℂ) :
    (omegaForm m i).val ((x,1),0,0) (0,0,(0,1)) = x^i.val := by
  change word m i ((x,1),0,0)*vertical (0,0,(0,1)) = _
  simp [word,vertical_val,alpha_val]

lemma independentPowers (m : ℕ) : LinearIndependent ℂ
    (fun i : Fin (m+1) => fun x : ℂ => x^i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let p : ℂ[X] := ∑ j, C (c j) * X^j.val
  have hp : p = 0 := by
    apply Polynomial.funext
    intro x
    have h := congrFun hc x
    simpa [p,eval_finsetSum,Finset.sum_apply] using h
  have h := congrArg (fun q : ℂ[X] => q.coeff i.val) hp
  simpa [p,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj] using h

lemma independent (m : ℕ) : LinearIndependent ℂ (omegaForm m) := by
  let ev : oneForms (atHeight m) →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun F x => F.val ((x,1),0,0) (0,0,(0,1))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have r : ev ∘ omegaForm m = fun i : Fin (m+1) => fun x : ℂ => x^i.val :=
    funext fun i => funext (evalWord m i)
  exact LinearIndependent.of_comp ev (by rw [r]; exact independentPowers m)

lemma growth (m : ℕ) : m+1 ≤ h10 (atHeight m) := by
  have finForm := finiteForms (atHeight m)
  simpa only [h10,Fintype.card_fin] using (independent m).fintype_card_le_finrank
end
end OMA.S_mo_373547

namespace OMA.S_mo_373547
open Set Topology Filter
noncomputable section

lemma liftedRange (t : ℂ) : range (fibreLift rel t) = parameter ⁻¹' {t} := by
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact rfl
  · obtain ⟨p,rfl⟩ := coverQ.surjective z
    intro h
    change p.val.1=t at h
    subst t
    exact ⟨⟨p.val.2,p.property⟩,rfl⟩

lemma localDeck (t : ℂ) (f : V → V) (x : V) (tr : transitionAt rel t f x) :
    ∃ g, f =ᶠ[𝓝 x] step t g := by
  obtain ⟨cf,e⟩ := tr
  obtain ⟨hx,hfx,pair⟩ := e.self_of_nhds
  let a : total := ⟨(t,x),hx⟩
  let b : total := ⟨(t,f x),hfx⟩
  obtain ⟨g,hg⟩ := (related a b).mp pair
  have eq : step t g x = f x := by
    have h := congrArg Prod.snd hg
    exact h
  obtain ⟨W,o,mem,inj⟩ := localChart b
  obtain ⟨S,hs,he⟩ := isOpen_induced_iff.mp o
  have h₁ : (t,f x) ∈ S := by
    rw [← he] at mem
    exact mem
  have h₂ : act g (t,x) ∈ S := by
    change (t,step t g x) ∈ S
    rw [eq];exact h₁
  have u : ContinuousAt (fun y => ((t,f y) : Orbit)) x := continuousAt_const.prodMk_nhds cf
  have v : ContinuousAt (fun y : V => act g (t,y)) x :=
    ((act_cont g).comp (continuous_const.prodMk continuous_id)).continuousAt
  refine ⟨g,?_⟩
  filter_upwards [e,u (hs.mem_nhds h₁),v (hs.mem_nhds h₂)] with y hy hy1 hy2
  obtain ⟨d₀,d₁,p⟩ := hy
  let q : total := ⟨(t,y),d₀⟩
  let z : total := ⟨(t,f y),d₁⟩
  have hq : deckMap g q ∈ W := by rw [← he];exact hy2
  have hz : z ∈ W := by rw [← he];exact hy1
  have p' : cover q = cover z := p
  have heq := inj hz hq (p'.symm.trans ((related q _).mpr ⟨g,rfl⟩))
  exact congrArg (fun u : total => u.val.2) heq

lemma actualForms (t : ℂ) : compatibleForms rel t = oneForms t := by
  ext F
  constructor
  · rintro ⟨h,b,c⟩
    refine ⟨h,b,?_⟩
    intro g x hx v
    apply c (step t g) x _ v
    constructor
    · exact ((act_cont g).comp (continuous_const.prodMk continuous_id)).snd.continuousAt
    · filter_upwards [isOpenΩ.mem_nhds hx] with y hy
      refine ⟨hy,step_in t g hy,?_⟩
      exact (related ⟨(t,y),hy⟩ ⟨(t,step t g y),step_in t g hy⟩).mpr ⟨g,rfl⟩
  · rintro ⟨h,b,c⟩
    refine ⟨h,b,?_⟩
    intro f x d v
    obtain ⟨hx,_⟩ := d.2.self_of_nhds
    obtain ⟨g,hg⟩ := localDeck t f x d
    rw [hg.self_of_nhds,hg.fderiv_eq]
    exact c g x hx v
end
end OMA.S_mo_373547

open OMA.S_mo_373547 in
theorem OMA.solution : type_of% @OMA.S_mo_373547.main := by
  have ge (m : ℕ) : m+1 ≤ hodge rel (((m+1 : ℕ):ℂ) * Real.log 2) := by
    rw [hodge,actualForms]; exact growth m
  refine ⟨rel,parameter,realFamily,liftedRange,localDeck,actualForms,?_,ge,?_⟩
  · intro t
    rw [actualForms]
    exact finiteForms t
  · exact Set.infinite_of_forall_exists_gt fun n => ⟨_,⟨_,rfl⟩,ge n⟩
