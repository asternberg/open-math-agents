import OMAStatements.S_mo_465982

namespace OMA.S_mo_465982
noncomputable section
open scoped ContDiff
variable {E : Model}

lemma frSmooth {A : Model} {u : A → A} (h : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (frame (A:=A) u) := by
  have d : ContDiff ℝ ∞ (fderiv ℝ u) := h.fderiv_right (by simp)
  exact (h.comp contDiff_fst).prodMk ((d.comp contDiff_fst).clm_comp contDiff_snd)

lemma tgSmooth {A : Model} {u : A → A} (h : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (tangent (A:=A) u) := by
  have d : ContDiff ℝ ∞ (fderiv ℝ u) := h.fderiv_right (by simp)
  exact (h.comp contDiff_fst).prodMk ((d.comp contDiff_fst).clm_apply contDiff_snd)

lemma hol (n : ℕ) (f : E → E) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (FF f n) ∧ ContDiff ℝ ∞ (TT f n) ∧ jet E n (FF f n) (TT f n) := by
  induction n with
  | zero => exact ⟨h,h,rfl⟩
  | succ n ih =>
    obtain ⟨u,v,j⟩ := ih
    exact ⟨frSmooth (A:=(level E n).V) u,tgSmooth (A:=(level E n).T) v,
      FF f n,TT f n,u,v,rfl,rfl,fun _ => ⟨_,_,j,fun _ _ => rfl,fun _ _ => rfl⟩⟩

lemma facts (E : Model) (n : ℕ) :
    let L := level E n
    Nonempty L.I ∧ (∀ i z, L.base (L.read i z) = L.foot z) ∧
    ∀ (p q : L.V), (∀ j, L.read j p = L.read j q) → p = q := by
  induction n with
  | zero => exact ⟨⟨()⟩,fun _ _ => rfl,fun _ _ h => h ()⟩
  | succ n ih =>
    let L := level E n
    obtain ⟨⟨i⟩,b,s⟩ := ih
    change Nonempty L.up.I ∧ _ ∧ ∀ (p q : L.V.fr), (∀ j, L.up.read j p = L.up.read j q) → p = q
    refine ⟨⟨(i,(0:L.V))⟩,?_,?_⟩
    · intro j p
      exact b j.1 p.1
    · rintro ⟨x,A⟩ ⟨y,B⟩ e
      apply Prod.ext
      · exact s x y (fun j => congrArg Prod.fst (e (j,(0:L.V))))
      · apply ContinuousLinearMap.ext
        intro u
        exact s (A u) (B u) (fun j => congrArg Prod.snd (e (j,u)))

lemma diffPair (L : Level E) (u : L.V → L.V) (v : L.T → L.T)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (h : ∀ p, takes L v p (u p))
    (p : L.V.fr) :
    takes L.up (tangent (A:=L.T) v) p (frame (A:=L.V) u p) := by
  rintro ⟨j,e⟩
  have he : L.read j ∘ u = v ∘ L.read j := funext fun x => h x j
  have t := congrArg (fun f : L.V → L.T => fderiv ℝ f p.1) he
  rw [fderiv_comp _ (L.read j).differentiable.differentiableAt
    ((hu.differentiable (by simp)) p.1),fderiv_comp _ ((hv.differentiable (by simp)) _)
    (L.read j).differentiable.differentiableAt,ContinuousLinearMap.fderiv,ContinuousLinearMap.fderiv] at t
  exact Prod.ext (h p.1 j) (DFunLike.congr_fun t (p.2 e))

lemma pairs (n : ℕ) (f : F E n → F E n) (g : T E n → T E n)
    (h : jet E n f g) : ∀ p, takes (level E n) g p (f p) := by
  induction n with
  | zero =>
    change f = g at h
    subst g
    exact fun p j => rfl
  | succ n ih =>
    obtain ⟨u,v,hu,hv,rfl,rfl,loc⟩ := h
    apply diffPair _ u v hu hv
    intro p j
    obtain ⟨w,t,h,e,d⟩ := loc ((level E n).foot p)
    rw [e _ rfl,d _ ((facts E n).2.1 _ _)]
    exact ih w t h p j
end
end OMA.S_mo_465982

namespace OMA.S_mo_465982
noncomputable section
variable {E : Model}
def back (L : Level E) (x y : E) (f k : L.V → L.V) :=
  ∀ p, L.foot p = x → L.foot (f p) = y ∧ k (f p) = p

lemma previous (L : Level E) (x y : E) (u w : L.V → L.V)
    (a : back L.up x y (frame (A:=L.V) u) (frame (A:=L.V) w)) :
    back L x y u w ∧ ∀ p, L.foot p = x →
      Function.LeftInverse (fderiv ℝ w (u p)) (fderiv ℝ u p) := by
  let I := ContinuousLinearMap.id ℝ L.V
  constructor
  · intro p hp
    have t := a (p,I) hp
    exact ⟨t.1,congrArg Prod.fst t.2⟩
  · intro p hp z
    have e := (a (p,I) hp).2
    have e' := congrArg (fun q : L.V.fr => q.2 z) e
    exact e'

lemma moveBack (L : Level E) {x y : E} {u w : L.V → L.V} (a : back L x y u w)
    {r s : L.V → L.V} (h : ∀ p, L.foot p = x → u p = r p)
    (k : ∀ p, L.foot p = y → w p = s p) : back L x y r s := by
  intro p hp
  obtain ⟨z,e⟩ := a p hp
  rw [← h p hp,← k _ z]
  exact ⟨z,e⟩

lemma preserve (n : ℕ) {f k : F E n → F E n} {g t : T E n → T E n}
    (hf : jet E n f g) (hk : jet E n k t) (x y : E)
    (a : back (level E n) x y f k) (b : back (level E n) y x k f)
    (p : F E n) (hp : point (level E n) x p) : (level E n).good (f p) := by
  induction n generalizing x y with
  | zero => exact True.intro
  | succ n ih =>
    let L := level E n
    obtain ⟨u,v,_,_,rfl,rfl,H⟩ := hf
    obtain ⟨w,z,_,_,rfl,rfl,K⟩ := hk
    obtain ⟨a0,ha⟩ := previous L x y u w a
    obtain ⟨b0,hb⟩ := previous L y x w u b
    obtain ⟨r,d,hr,h1,_⟩ := H x
    obtain ⟨s,c,hs,h2,_⟩ := K y
    change L.V.fr at p
    have hpx : L.foot p.1 = x := hp.1
    have hpy := a0 p.1 hpx
    have first := ih hr hs x y (moveBack L a0 h1 h2) (moveBack L b0 h2 h1)
      p.1 ⟨hpx,hp.2.1⟩
    change L.good (r p.1) at first
    rw [← h1 _ hpx] at first
    have second := hb _ hpy.1
    rw [hpy.2] at second
    have bij : Function.Bijective (fderiv ℝ u p.1) :=
      ⟨(ha _ hpx).injective,second.surjective⟩
    exact ⟨first,bij.comp hp.2.2⟩
end
end OMA.S_mo_465982

namespace OMA.S_mo_465982
noncomputable section
open scoped ContDiff
variable {E : Model} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma columns (A : Model) (f : X → A →L[ℝ] A)
    (h : ∀ e, ContDiff ℝ ∞ fun x => f x e) : ContDiff ℝ ∞ f := by
  let b := Module.finBasis ℝ A
  let P (i) := ContinuousLinearMap.smulRightL ℝ A A (b.coord i).toContinuousLinearMap
  have eq : f = fun x => ∑ i, P i (f x (b i)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    change f x v = ∑ i, b.repr v i • f x (b i)
    simpa only [map_sum,map_smul] using (congrArg (f x) (b.sum_repr v)).symm
  rw [eq]
  exact ContDiff.sum fun i _ => (P i).contDiff.comp (h _)

lemma readSmooth (E : Model) (n : ℕ) (u : X → F E n)
    (h : ∀ j, ContDiff ℝ ∞ ((level E n).read j ∘ u)) :
    ContDiff ℝ ∞ u := by
  induction n with
  | zero => exact h ()
  | succ n ih =>
    let L := level E n
    change X → L.V.fr at u
    change ∀ j, ContDiff ℝ ∞ (L.up.read j ∘ u) at h
    have h1 : ContDiff ℝ ∞ (fun x => (u x).1) :=
      ih _ (fun j => (h (j,(0:L.V))).fst)
    have h2 : ContDiff ℝ ∞ (fun x => (u x).2) := by
      apply columns L.V
      intro e
      exact ih _ (fun j => (h (j,e)).snd)
    exact h1.prodMk h2

lemma lower (E : Model) (n : ℕ) (g : T E n → T E n) :
    higher E n g ↔ ∃! f, jet E n f g := by
  induction n with
  | zero => exact ⟨fun _ => ⟨g,rfl,fun _ h => h⟩,fun _ => True.intro⟩
  | succ n ih =>
    let L := level E n
    constructor
    · obtain ⟨_,foot,_⟩ := facts E n
      rintro ⟨v,hv,rfl,loc⟩
      choose k hk hd using loc
      choose a ha using fun x => (ih (k x) |>.mp (hk x)).exists
      let u : L.V → L.V := fun p => a (L.foot p) p
      have h (j) : L.read j ∘ u = v ∘ L.read j := by
        funext p
        exact (pairs n _ _ (ha (L.foot p)) p j).trans (hd _ _ (foot j p)).symm
      have hu : ContDiff ℝ ∞ u := by
        apply readSmooth E n
        intro i
        rw [show (level E n).read i ∘ u = _ from h i]
        exact hv.comp (L.read i).contDiff
      have J : jet E (n+1) (frame (A:=L.V) u) (tangent (A:=L.T) v) :=
        ⟨u,v,hu,hv,rfl,rfl,fun x => ⟨a x,k x,ha x,
          fun p hp => congrArg (fun y => a y p) hp,hd x⟩⟩
      refine ⟨_,J,?_⟩
      intro b hb
      funext p
      apply (facts E (n+1)).2.2
      intro i
      exact (pairs _ _ _ hb p i).trans (pairs _ _ _ J p i).symm
    · rintro ⟨f,hf,_⟩
      obtain ⟨u,v,_,hv,rfl,rfl,loc⟩ := hf
      refine ⟨v,hv,rfl,?_⟩
      intro x
      obtain ⟨a,k,ha,_,hd⟩ := loc x
      refine ⟨k,(ih k).mpr ?_,hd⟩
      refine ⟨a,ha,?_⟩
      intro b hb
      funext p
      exact (facts E n).2.2 _ _ fun i =>
        (pairs _ _ _ hb p i).trans (pairs _ _ _ ha p i).symm
end
end OMA.S_mo_465982

open OMA.S_mo_465982
theorem OMA.solution : type_of% @OMA.S_mo_465982.main := by
  intro E n
  obtain ⟨⟨j0⟩,foot,sep⟩ := facts E n
  refine ⟨fun f hf => (hol n f hf).2.2,lower E n,fun f g h => pairs n f g h,sep,?_,?_,?_⟩
  · intro hn f g h
    cases n with
    | zero => exact (Nat.not_lt_zero _ hn).elim
    | succ k =>
      obtain ⟨u,v,hu,_,rfl,_,_⟩ := h
      exact frSmooth (A:=(level E k).V) hu
  · intro f g u v hf hu x he p hp
    exact sep _ _ fun j => (pairs _ _ _ hf p j).trans
      ((he _ ((foot j p).trans hp)).trans (pairs _ _ _ hu p j).symm)
  intro B x g hg base unit comp
  choose f hf using fun i j => ((lower E n _).mp (hg i j)).exists
  let L := level E n
  have nat (i j : B) (p : L.V) : takes L (g i j) p (f i j p) := pairs _ _ _ (hf i j) _
  have transfer (i j : B) : back L (x i) (x j) (f i j) (f j i) := by
    intro p h
    have bp (k) := (foot k p).trans h
    constructor
    · exact (foot j0 (f i j p)).symm.trans
        (((congrArg L.base (nat i j p j0))).trans (base i j _ (bp j0)))
    · apply sep
      intro k
      exact (nat j i (f i j p) k).trans ((congrArg (g j i) (nat i j p k)).trans
        ((comp i j i _ (bp k)).trans (unit i _ (bp k))))
  intro i p hp
  have e : f i i p = p := by
    apply sep
    intro k
    exact (nat i i p k).trans (unit i _ ((foot k p).trans hp.1))
  refine ⟨fun j => f i j p,⟨e,?_,?_⟩,?_⟩
  · intro j
    exact ⟨(transfer i j p hp.1).1,preserve _ (hf i j) (hf j i) _ _
      (transfer i j) (transfer j i) p hp⟩
  · intro j k r
    exact (nat i k p r).trans (((congrArg (g j k) (nat i j p r)).trans
      (comp i j k _ ((foot r p).trans hp.1))).symm)
  · rintro a ⟨ha,_,he⟩
    funext j
    apply sep
    intro r
    exact (he i j r).trans ((congrArg (fun y => g i j (L.read r y)) ha).trans (nat i j p r).symm)
