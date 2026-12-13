import OMAStatements.S_mo_514360

namespace OMA.S_mo_514360
variable {I G : Type} [Group G] {edge : I → I → G → Prop}
    {i j k : I} {g h : G} {a : I → G}

lemma join (e : Walk edge i j g) (d : Walk edge j k h) : Walk edge i k (h*g) := by
  induction d with
  | empty => rw [one_mul];exact e
  | push path move ih => rw [mul_assoc];exact .push ih move

lemma rev (sym : ∀ i j g, edge i j g → edge j i g⁻¹)
    (e : Walk edge i j g) : Walk edge j i g⁻¹ := by
  induction e with
  | empty => rw [inv_one];exact .empty _
  | @push j k g h p l ih =>
    rw [mul_inv_rev]
    have q : Walk edge k j h⁻¹ := by simpa using Walk.push (.empty k) (sym _ _ _ l)
    exact join q ih

lemma fitted (ha : fits edge a) (e : Walk edge i j g) : a j * g = a i := by
  induction e with
  | empty => rw [mul_one]
  | push path move ih => rw [← mul_assoc,ha _ _ _ move,ih]

lemma unique {base : I} (conn : ∀ i, ∃ g, Walk edge base i g)
    (ha : fits edge a) (c : I → G) (hc : fits edge c) :
    ∃! z : G, ∀ i, c i = z * a i := by
  refine ⟨c base * (a base)⁻¹,?_,?_⟩
  · intro i
    obtain ⟨g,p⟩ := conn i
    rw [← fitted ha p,← fitted hc p]
    group
  · intro z hz
    rw [hz base,mul_inv_cancel_right]

lemma frames {base : I} (sym : ∀ i j g, edge i j g → edge j i g⁻¹)
    (conn : ∀ i, ∃ g, Walk edge base i g) (cycles : ∀ g, Walk edge base base g → g = 1) :
    ∃ a, fits edge a := by
  choose f hf using conn
  refine ⟨fun i => (f i)⁻¹,?_⟩
  intro i j g e
  have eq := cycles _ (join ((hf i).push e) (rev sym (hf j)))
  exact mul_right_cancel (b:=f i) (by rw [mul_assoc,eq,inv_mul_cancel])

variable {P : Type} [Group P] [MulAction P I] (b : P → I → G)

lemma toAction {base : I} (sym : ∀ i j g, edge i j g → edge j i g⁻¹) (conn : ∀ i, ∃ g, Walk edge base i g)
    (ha : fits edge a) (comp : ∀ p r i, b (p*r) i = b p (r • i) * b r i)
    (sq : ∀ (p : P) i j g, edge i j g → ∀ h, Walk edge (p • i) (p • j) h → h*b p i = b p j*g) :
    ∃ ρ : P →* G, ∀ p i, a (p • i) * b p i = ρ p * a i := by
  have path (i j) : ∃ g, Walk edge i j g := by
    obtain ⟨r,hr⟩ := conn i
    obtain ⟨t,ht⟩ := conn j
    exact ⟨_,join (rev sym hr) ht⟩
  have hf (p : P) : fits edge (fun i => a (p • i) * b p i) := by
    intro i j g e
    obtain ⟨h,hh⟩ := path (p • i) (p • j)
    rw [mul_assoc, ← sq p i j g e h hh,← mul_assoc,fitted ha hh]
  choose f h using fun p => (unique conn ha _ (hf p)).exists
  have law (p r : P) : f (p*r) = f p * f r := by
    apply mul_right_cancel (b:=a base)
    rw [← h,comp,mul_smul,← mul_assoc,h,mul_assoc,h,mul_assoc]
  exact ⟨MonoidHom.mk' f law,h⟩
end OMA.S_mo_514360

open OMA.S_mo_514360 Topology Function
open scoped Classical

theorem OMA.solution : type_of% @OMA.S_mo_514360.main := by
  intro I G P U Z X _ _ _ _ _ _ _ _ _ _ q label chart edge base b hq hl hc sym conn seam pq pl pc
  constructor
  · rintro ⟨loops,comp,sq⟩
    obtain ⟨a,ha⟩ := frames sym conn loops
    obtain ⟨ρ,hρ⟩ := toAction b sym conn ha comp sq
    let f (u : U) := a (label u) • chart u
    have cf : Continuous f := by
      apply continuous_iff_continuousAt.mpr
      intro u
      have ef : f =ᶠ[𝓝 u] a (label u) • chart := by
        filter_upwards [(IsLocallyConstant.iff_eventually_eq label).mp hl u] with v hv
        change a (label v) • chart v = a (label u) • chart v
        rw [hv]
      exact (continuousAt_congr ef).mpr (hc.const_smul _).continuousAt
    have well (u v : U) (e : q u = q v) : f u = f v := by
      obtain ⟨g,path,eq⟩ := seam u v e
      unfold f
      rw [eq,← mul_smul,fitted ha path]
    let D := f ∘ surjInv hq.surjective
    have val (u) : D (q u) = f u := well _ _ (surjInv_eq _ _)
    refine ⟨a,ρ,D,ha,hρ,hq.continuous_iff.mpr ?_,val,?_,?_,unique conn ha⟩
    · rwa [show D ∘ q = f from funext val]
    · intro p z
      obtain ⟨u,rfl⟩ := hq.surjective z
      rw [← pq,val,val]
      unfold f
      rw [pl,pc,← mul_smul,hρ,mul_smul]
    · intro u v e
      rw [val,val]
      unfold f
      rw [e,dist_smul]
  · rintro ⟨a,ρ,D,ha,hρ,_⟩
    refine ⟨?_,?_,?_⟩
    · intro g walk
      exact mul_left_cancel ((fitted ha walk).trans (mul_one _).symm)
    · intro p r i
      apply mul_left_cancel (a:=a ((p*r) • i))
      rw [hρ,map_mul,mul_assoc,← hρ,← mul_assoc,← hρ,mul_smul,mul_assoc]
    · intro p i j g e h w
      apply mul_left_cancel (a:=a (p • j))
      rw [← mul_assoc,fitted ha w,hρ,← mul_assoc,hρ,mul_assoc,ha _ _ _ e]
