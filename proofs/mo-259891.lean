import OMAStatements.S_mo_259891

/- The graph transfer and compact basis lemmas are reused from @asternberg,
   https://github.com/lefttosolve2/open-math-agents/pull/286847 (MO 374489). -/
namespace OMA.S_mo_259891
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

lemma characterize [T2Space X] (u : charts U) : free X ↔ root (graph U) (covers U) := by
  classical
  constructor
  · rintro ⟨f,cf,iv,fx⟩
    let h : X ≃ₜ X := ⟨⟨f,f,iv,iv⟩,cf,cf⟩
    refine ⟨across U U h,factor u u h,fun a => ?_⟩
    let good := {i | ∀ x ∈ U i, f x ∉ U i}
    have cv : closure (U a) ⊆ ⋃ i ∈ good, U i := by
      intro x _
      obtain ⟨O,W,oo,wo,ox,wx,d⟩ := t2_separation (fx x).symm
      obtain ⟨i,hi,sub⟩ := fine u (show x ∈ O ∩ f ⁻¹' W from ⟨ox,wx⟩)
        (oo.inter (wo.preimage cf))
      refine mem_iUnion₂.mpr ⟨i,?_,hi⟩
      exact fun z hz hn => Set.disjoint_left.mp d (sub (subset_closure hn)).1
        (sub (subset_closure hz)).2
    obtain ⟨t,ht,ft,c⟩ := (u.1 a).2.2.elim_finite_subcover_image (c:=U)
      (fun i _ => (u.1 i).1) cv
    refine ⟨ft.toFinset,by simpa only [covers,Set.Finite.mem_toFinset] using c,?_⟩
    rintro i hi ⟨k,l,ki,kl,li⟩
    obtain ⟨x,hx⟩ := (u.1 k).2.1
    exact ht (ft.mem_toFinset.mp hi) x (ki (subset_closure hx))
      (li (mem_image_of_mem h (subset_closure (kl (subset_closure hx)))))
  · rintro ⟨R,a,safe⟩
    obtain ⟨f,p⟩ := transfer u u a a
    have gf := back u a p p
    refine ⟨f,cont u u a p p gf,gf,fun x fix => ?_⟩
    obtain ⟨j,hj,_⟩ := fine u (mem_univ x) isOpen_univ
    obtain ⟨t,c,h⟩ := safe j
    obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp (c (subset_closure hj))
    obtain ⟨l,xl,li⟩ := fine u xi (u.1 i).1
    obtain ⟨m,r,s⟩ := (a l i).mp li
    have xm := p x l m xl r
    rw [fix] at xm
    obtain ⟨k,_,sub⟩ := fine u (show x ∈ U i ∩ U m from ⟨xi,xm⟩) ((u.1 i).1.inter (u.1 m).1)
    exact h i hi ⟨k,m,sub.trans inter_subset_left,sub.trans inter_subset_right,s⟩
end OMA.S_mo_259891

namespace OMA.S_mo_259891
noncomputable section
open Topology Set Complex
open scoped ComplexConjugate
lemma re_deck (b : Bool) (n : ℤ) (z : ℂ) :
    (deck b n z).re = z.re + n := by unfold deck; split <;> simp
lemma contDeck (b : Bool) (n : ℤ) : Continuous (deck b n) := by
  unfold deck
  by_cases h : b = true ∧ n % 2 = 1
  · simp only [if_pos h];exact Complex.continuous_conj.add continuous_const
  · simp only [if_neg h];exact continuous_id.add continuous_const
lemma deck_zero (b : Bool) (z : ℂ) : deck b 0 z = z := by simp [deck]
lemma deck_add (b : Bool) (n m : ℤ) (z : ℂ) :
    deck b (n+m) z = deck b n (deck b m z) := by
  cases b
  · simp [deck];ring
  · have pl : (n+m) % 2 = 1 ↔ ¬ (n % 2 = 1 ↔ m % 2 = 1) := by omega
    by_cases hn : n % 2 = 1 <;> by_cases hm : m % 2 = 1 <;>
      simp [deck,pl,hn,hm] <;> ring

lemma makeModel (b : Bool) : ∃ (M : Type) (_ : TopologicalSpace M), model b M := by
  let action : AddAction ℤ ℂ := {
    vadd := deck b
    zero_vadd := deck_zero b
    add_vadd := deck_add b }
  let r : Setoid ℂ := AddAction.orbitRel ℤ ℂ
  let p : ℂ → Quotient r := Quotient.mk'
  have cov : IsAddQuotientCoveringMap p ℤ := by
    refine { toIsQuotientMap := isQuotientMap_quotient_mk'
             continuous_const_vadd := contDeck b
             apply_eq_iff_mem_orbit := Quotient.eq
             disjoint := ?_ }
    intro z
    let U := {w : ℂ | z.re - 1/3 < w.re ∧ w.re < z.re + 1/3}
    have h : U ∈ 𝓝 z :=
      ((isOpen_lt continuous_const continuous_re).inter
        (isOpen_lt continuous_re continuous_const)).mem_nhds (show z.re - 1/3 < z.re ∧ z.re < z.re + 1/3 from ⟨by linarith,by linarith⟩)
    refine ⟨U,h,?_⟩
    rintro n ⟨w,⟨v,hv,rfl⟩,hw⟩
    change z.re - 1/3 < (deck b n v).re ∧ (deck b n v).re < z.re + 1/3 at hw
    rw [re_deck] at hw
    change z.re - 1/3 < v.re ∧ v.re < z.re + 1/3 at hv
    have hn : (-1:ℤ) < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
    have hm : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
    omega
  refine ⟨Quotient r,inferInstance,p,cov.isCoveringMap,cov.surjective,fun z w => ?_⟩
  rw [cov.apply_eq_iff_mem_orbit,AddAction.mem_orbit_iff]
  exact exists_congr (fun _ => eq_comm)

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
lemma descend {p : X → Y} (hp : IsOpenMap p) (cp : Continuous p) (sp : Function.Surjective p)
    (f : X → Z) (cf : Continuous f) (hf : ∀ x y, p x = p y → f x = f y) :
    ∃ g : C(Y,Z), ∀ x, g (p x) = f x := by
  choose s hs using (fun y => sp y)
  have h : (f ∘ s) ∘ p = f := funext fun x => hf _ _ (hs _)
  refine ⟨⟨f ∘ s,(hp.isQuotientMap cp sp).continuous_iff.mpr (by rwa [h])⟩,?_⟩
  exact fun x => congrFun h x

lemma cylinder (c : model false X) : free X := by
  obtain ⟨p,h,s,e⟩ := c
  have r (z w : ℂ) (eq : p z = p w) : p (z+1/2) = p (w+1/2) := by
    obtain ⟨n,rfl⟩ := (e z w).mp eq
    apply (e _ _).mpr
    refine ⟨n,?_⟩
    simp [deck];ring
  obtain ⟨g,hg⟩ := descend h.isOpenMap h.continuous s (fun z => p (z+1/2))
    (h.continuous.comp (continuous_id.add continuous_const)) r
  refine ⟨g,g.continuous,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := s x
    rw [hg,hg]
    exact (e _ _).mpr ⟨1,by simp [deck];ring⟩
  · intro x
    obtain ⟨z,rfl⟩ := s x
    rw [hg]
    intro a
    obtain ⟨n,hn⟩ := (e _ _).mp a
    have t := congrArg Complex.re hn
    rw [re_deck] at t
    norm_num at t
    have l : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
    have r : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
    omega
end
end OMA.S_mo_259891

namespace OMA.S_mo_259891
noncomputable section
open Complex Topology
open scoped ComplexConjugate
variable {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
lemma logLift (f : A → ℂ) (cf : Continuous f) (nz : ∀ a, f a ≠ 0) (a : A) :
    ∃ g : A → ℂ, Continuous g ∧ ∀ x, exp (g x) = f x := by
  obtain ⟨g,⟨_,he⟩,_⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨f,cf⟩ : C(A,ℂ)) (a₀:=a) (e₀:=log (f a)) (exp_log (nz a)) nz
  exact ⟨g,g.continuous,fun x => congrFun he x⟩

omit [LocallyPathConnectedSpace A] in
lemma compareLifts {f g : A → ℂ} (cf : Continuous f) (cg : Continuous g)
    (eq : ∀ a, exp (f a) = exp (g a)) (x : A) :
    ∃ n : ℤ, ∀ a, f a = g a + n * (2 * (Real.pi:ℂ) * I) := by
  obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp (eq x)
  refine ⟨n,?_⟩
  have same : (fun z : ℂ => (⟨exp z, exp_ne_zero _⟩ : {z : ℂ // z ≠ 0})) ∘ f =
      (fun z : ℂ => (⟨exp z, exp_ne_zero _⟩ : {z : ℂ // z ≠ 0})) ∘
        (fun a => g a + n * (2 * (Real.pi:ℂ) * I)) := by
    ext a
    simp only [Function.comp_apply,exp_add,exp_int_mul_two_pi_mul_I,mul_one,eq]
  exact congrFun (isCoveringMap_exp.eq_of_comp_eq cf (cg.add continuous_const) same x hn)

lemma planeFixed {F : ℂ → ℂ} (cf : Continuous F) (iv : Function.Involutive F)
    (nf : ∀ z, F z ≠ z) : False := by
  obtain ⟨g,cg,h⟩ := logLift (fun z => F z-z) (cf.sub continuous_id)
    (fun z => sub_ne_zero.mpr (nf z)) 0
  have ne (z : ℂ) : exp (g (F z)) = exp (g z + Real.pi * I) := by
    rw [exp_add,exp_pi_mul_I,h,h,iv z];ring
  obtain ⟨n,hn⟩ := compareLifts (cg.comp cf) (cg.add continuous_const) ne 0
  have e : g (F 0) = g 0 + Real.pi * I + n * (2 * (Real.pi:ℂ) * I) := hn 0
  have d : g (F (F 0)) = g (F 0) + Real.pi * I + n * (2 * (Real.pi:ℂ) * I) := hn (F 0)
  rw [iv 0,e] at d
  have a : ((1:ℂ)+2*n) * (2 * (Real.pi:ℂ) * I) = 0 := by linear_combination -d
  have b := (mul_eq_zero.mp a).resolve_right (by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero)
  have t : (1:ℤ)+2*n = 0 := by exact_mod_cast b
  omega

lemma conjugateSquare {F : ℂ → ℂ} (cf : Continuous F) {a : ℂ}
    (sq : ∀ z, F (F z) = conj z + a) : False := by
  have inj : Function.Injective F := by
    intro z w e
    have d := congrArg F e
    rw [sq,sq] at d
    exact (starRingEnd ℂ).injective (add_right_cancel d)
  let d (p : ℂ × ℂ) := F (p.1 + exp p.2) - F p.1
  have dc : Continuous d :=
    (cf.comp (continuous_fst.add (continuous_exp.comp continuous_snd))).sub (cf.comp continuous_fst)
  have dn (p : ℂ × ℂ) : d p ≠ 0 :=
    sub_ne_zero.mpr (inj.ne (by simp))
  obtain ⟨D,cD,h⟩ := logLift d dc dn 0
  have shift (p : ℂ × ℂ) : exp (D (p.1,p.2+(2 * (Real.pi:ℂ) * I))) = exp (D p) := by
    rw [h,h];simp [d,exp_add,exp_two_pi_mul_I]
  obtain ⟨n,s⟩ := compareLifts
    (cD.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))) cD shift 0
  have s1 (x y : ℂ) : D (x,y+(2 * (Real.pi:ℂ) * I)) = D (x,y) + n*(2 * (Real.pi:ℂ) * I) := s (x,y)
  have sn (x y : ℂ) (m : ℤ) : D (x,y+m*(2 * (Real.pi:ℂ) * I)) = D (x,y) + m*(n*(2 * (Real.pi:ℂ) * I)) := by
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih =>
      push_cast at *
      rw [add_mul,one_mul,←add_assoc,s1,ih];ring
    | pred m ih =>
      push_cast at *
      have e := s1 x (y+(-(m:ℂ)-1)*(2 * (Real.pi:ℂ) * I))
      rw [show y+(-(m:ℂ)-1)*(2 * (Real.pi:ℂ) * I) + (2 * (Real.pi:ℂ) * I) = y+(-(m:ℂ))*(2 * (Real.pi:ℂ) * I) by ring,ih] at e
      linear_combination -e
  have dbl (p : ℂ × ℂ) : exp (D (F p.1,D p)) = exp (conj p.2) := by
    rw [h,exp_conj];simp [d,h,sq]
  obtain ⟨k,hk⟩ := compareLifts (cD.comp ((cf.comp continuous_fst).prodMk cD))
    (Complex.continuous_conj.comp continuous_snd) dbl 0
  have eq (w : ℂ) : D (F 0,D (0,w)) = conj w + k*(2 * (Real.pi:ℂ) * I) := hk (0,w)
  have q := eq (0+(2 * (Real.pi:ℂ) * I))
  rw [s1,sn,eq,map_add,map_zero,zero_add] at q
  have cp : conj (2 * (Real.pi:ℂ) * I) = -(2 * (Real.pi:ℂ) * I) := by simp [show (2:ℂ) = 1+1 by norm_num]
  rw [cp] at q
  have e : ((n:ℂ)^2 + 1) * (2 * (Real.pi:ℂ) * I) = 0 := by linear_combination q
  have b := (mul_eq_zero.mp e).resolve_right (by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero)
  have t : (n:ℤ)^2+1 = 0 := by exact_mod_cast b
  nlinarith [sq_nonneg n]
end
end OMA.S_mo_259891

namespace OMA.S_mo_259891
noncomputable section
open Complex Topology Set
open scoped ComplexConjugate
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {b d : Bool}
  {p : ℂ → X} {q : ℂ → Y}

lemma baseMap (hp : IsCoveringMap p) (sp : Function.Surjective p)
    (ep : ∀ z w, p z = p w ↔ ∃ n, z = deck b n w)
    (hq : IsCoveringMap q) (eq : ∀ z w, q z = q w ↔ ∃ n, z = deck d n w) :
    ∃ f : C(X,Y), ∀ z : ℂ, f (p z) = q z.re := by
  refine descend hp.isOpenMap hp.continuous sp (fun z => q z.re)
    (hq.continuous.comp (continuous_ofReal.comp continuous_re)) ?_
  intro z w h
  obtain ⟨n,rfl⟩ := (ep z w).mp h
  rw [re_deck]
  exact (eq _ _).mpr ⟨n,by unfold deck; split <;> simp⟩

def shrink (t : ℝ) (z : ℂ) : ℂ := z.re + (t:ℂ) * (z - z.re)
lemma commute (t : ℝ) (z : ℂ) (b : Bool) (n : ℤ) :
    shrink t (deck b n z) = deck b n (shrink t z) := by
  unfold shrink
  rw [re_deck]
  unfold deck
  split <;> simp <;> ring

lemma retract (hp : IsCoveringMap p) (sp : Function.Surjective p)
    (ep : ∀ z w, p z = p w ↔ ∃ n, z = deck b n w)
    (f : C(X,X)) (h : ∀ z : ℂ, f (p z) = p z.re) :
    f.Homotopic (ContinuousMap.id X) := by
  let r : unitInterval × ℂ → unitInterval × X := Prod.map id p
  have op : IsOpenMap r := IsOpenMap.id.prodMap hp.isOpenMap
  have sr : Function.Surjective r := by
    rintro ⟨t,x⟩
    obtain ⟨z,rfl⟩ := sp x
    exact ⟨(t,z),rfl⟩
  have cr : Continuous r := continuous_id.prodMap hp.continuous
  have ct : Continuous (fun a : unitInterval × ℂ => p (shrink a.1 a.2)) := by
    apply hp.continuous.comp
    unfold shrink
    fun_prop
  have hq : ∀ a b, r a = r b → p (shrink a.1 a.2) = p (shrink b.1 b.2) := by
    rintro ⟨t,z⟩ ⟨u,w⟩ hzw
    have ht : t = u := congrArg Prod.fst hzw
    subst u
    obtain ⟨n,rfl⟩ := (ep z w).mp (congrArg Prod.snd hzw)
    exact (ep _ _).mpr ⟨n,commute t w b n⟩
  obtain ⟨H,hH⟩ := descend op cr sr _ ct hq
  refine ⟨H,?_,?_⟩
  · intro x
    obtain ⟨z,rfl⟩ := sp x
    change H (r (0,z)) = f (p z)
    rw [hH,h]
    simp [shrink]
  · intro x
    obtain ⟨z,rfl⟩ := sp x
    change H (r (1,z)) = p z
    rw [hH]
    simp [shrink]

lemma sameType (c : model false X) (m : model true Y) :
    Nonempty (ContinuousMap.HomotopyEquiv X Y) := by
  obtain ⟨p,hp,sp,ep⟩ := c
  obtain ⟨q,hq,sq,eq⟩ := m
  obtain ⟨f,hf⟩ := baseMap hp sp ep hq eq
  obtain ⟨g,hg⟩ := baseMap hq sq eq hp ep
  refine ⟨⟨f,g,retract hp sp ep _ ?_,retract hq sq eq _ ?_⟩⟩
  · intro z
    rw [ContinuousMap.comp_apply,hf,hg,ofReal_re]
  · intro z
    rw [ContinuousMap.comp_apply,hg,hf,ofReal_re]
end
end OMA.S_mo_259891

namespace OMA.S_mo_259891
noncomputable section
open Complex Topology Set
open scoped ComplexConjugate

lemma mobius {M : Type} [TopologicalSpace M] (m : model true M) : ¬ free M := by
  obtain ⟨p,hp,sp,ep⟩ := m
  rintro ⟨f,cf,iv,nf⟩
  obtain ⟨a,ha⟩ := sp (f (p 0))
  obtain ⟨G,⟨_,hg⟩,_⟩ := hp.existsUnique_continuousMap_lifts
    (⟨f ∘ p, cf.comp hp.continuous⟩ : C(ℂ,M)) 0 a ha
  let F : ℂ → ℂ := G
  have cF : Continuous F := G.continuous
  have h (z : ℂ) : p (F z) = f (p z) := congrFun hg z
  have deckLift (u v : ℂ → ℂ) (cu : Continuous u) (cv : Continuous v)
      (e : ∀ z, p (u z) = p (v z)) : ∃ n, ∀ z, u z = deck true n (v z) := by
    obtain ⟨n,hn⟩ := (ep _ _).mp (e 0)
    have eq : p ∘ u = p ∘ (deck true n ∘ v) := funext fun z =>
      (e z).trans ((ep _ _).mpr ⟨n,rfl⟩).symm
    exact ⟨n,congrFun (hp.eq_of_comp_eq cu ((contDeck true n).comp cv) eq 0 hn)⟩
  have hh (z : ℂ) : p (F (F z)) = p z := by rw [h,h,iv (p z)]
  obtain ⟨n,sq⟩ := deckLift (fun z => F (F z)) id (cF.comp cF) continuous_id hh
  change ∀ z, F (F z) = deck true n z at sq
  by_cases odd : n % 2 = 1
  · apply conjugateSquare cF (a:=(n:ℂ))
    exact fun z => by rw [sq];simp [deck,odd]
  let k := -(n/2)
  have kn : k+k+n = 0 := by unfold k;omega
  have pd (r : ℤ) (z : ℂ) : p (deck true r z) = p z := (ep _ _).mpr ⟨r,rfl⟩
  obtain ⟨l,cl⟩ := deckLift (fun z => F (deck true k z)) F (cF.comp (contDeck true k)) cF
    (fun z => by rw [h,pd,h])
  have eqk : k = l := by
    have d (z : ℂ) : F (deck true (k+k) z) = deck true (l+l) (F z) := by
      rw [deck_add,cl,cl,deck_add true l]
    have dk : F (deck true (k+k) (F (F 0))) = F 0 := by
      rw [sq,←deck_add,kn,deck_zero]
    rw [d,sq (F 0),←deck_add] at dk
    have eq := congrArg Complex.re dk
    rw [re_deck] at eq
    have m : ((l+l+n : ℤ):ℝ) = 0 := by linarith
    have t : l+l+n = 0 := by exact_mod_cast m
    omega
  subst l
  apply planeFixed ((contDeck true k).comp cF)
  · intro z
    change deck true k (F (deck true k (F z))) = z
    rw [cl,sq,←deck_add,←deck_add,kn,deck_zero]
  · intro z hz
    have m := congrArg p hz
    change p (deck true k (F z)) = p z at m
    rw [pd,h] at m
    exact nf (p z) m
end
end OMA.S_mo_259891
open OMA.S_mo_259891
theorem OMA.solution : type_of% @OMA.S_mo_259891.main := by
  refine ⟨build,fun X I _ _ U u => characterize u,?_⟩
  obtain ⟨C,t,c⟩ := makeModel false
  obtain ⟨M,r,m⟩ := makeModel true
  exact ⟨C,M,t,r,c,m,sameType c m,cylinder c,mobius m⟩
