import OMAStatements.S_mo_428534

namespace OMA.S_mo_428534
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

lemma detection (X S : Scheme.{0}) (q : X ⟶ S) : test q ↔ bundle q := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨u,fun i => ?_⟩
    obtain ⟨z,f,c,s,m⟩ := h i
    let l := prod.lift (pullback.snd q (u.f i)) z
    have : IsIso l := Flat.isIso_of_surjective_of_mono l
    exact ⟨asIso l, prod.lift_fst _ _⟩
  · rintro ⟨u,h⟩
    refine ⟨u,fun i => ?_⟩
    obtain ⟨e,hp⟩ := h i
    refine ⟨e.hom ≫ prod.snd,?_⟩
    have he : prod.lift (pullback.snd q (u.f i)) (e.hom ≫ prod.snd) = e.hom := by
      apply prod.hom_ext
      · exact (prod.lift_fst _ _).trans hp.symm
      · exact prod.lift_snd _ _
    dsimp only
    rw [he]
    exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

lemma idem (X : Scheme.{0}) (e : X ⟶ X) (he : e ≫ e = e) :
    ∃ q : X ⟶ equalizer e (𝟙 X),
        q ≫ equalizer.ι e (𝟙 X) = e ∧ equalizer.ι e (𝟙 X) ≫ q = 𝟙 _ ∧
        baseFor e (𝟙 X) q ∧ (test q ↔ bundle q) := by
  let q := equalizer.lift e (show e ≫ e = e ≫ 𝟙 X by rw [he,Category.comp_id])
  let j := equalizer.ι e (𝟙 X)
  have i : q ≫ j = e := equalizer.lift_ι _ _
  have a : j ≫ e = j := (equalizer.condition _ _).trans (Category.comp_id _)
  have b : j ≫ q = 𝟙 _ := by
    rw [← cancel_mono j,Category.assoc,i,a,Category.id_comp]
  refine ⟨q,i,b,⟨?_,?_⟩,detection _ _ q⟩
  · rw [← cancel_mono j,Category.assoc,i,he,Category.id_comp,i]
  · intro W h hh
    refine ⟨j ≫ h,?_,?_⟩
    · change q ≫ j ≫ h = h
      rw [← Category.assoc,i,hh,Category.id_comp]
    · intro g hg
      rw [← hg,← Category.assoc,b,Category.id_comp]

lemma fpqc (X S : Scheme.{0}) (q : X ⟶ S) [Flat q] [QuasiCompact q] [Surjective q] :
    baseFor (pullback.fst q q) (pullback.snd q q) q := by
  refine ⟨pullback.condition,?_⟩
  intro W h hh
  obtain ⟨g,hg⟩ := IsRegularEpi.exists_of_isKernelPair q (IsPullback.of_hasPullback _ _) h hh
  refine ⟨g,hg,fun l hl => (cancel_epi q).mp (hl.trans hg.symm)⟩

lemma compare (X R S T : Scheme.{0}) (a b : R ⟶ X) (q : X ⟶ S) (p : X ⟶ T)
    (h : baseFor a b q) (k : baseFor a b p) : ∃! e : S ≅ T, q ≫ e.hom = p := by
  obtain ⟨f,hf,hfu⟩ := h.2 _ p k.1
  obtain ⟨g,hg,_⟩ := k.2 _ q h.1
  have fg : f ≫ g = 𝟙 _ := (h.2 _ q h.1).unique (by rw [← Category.assoc,hf,hg]) (Category.comp_id _)
  have gf : g ≫ f = 𝟙 _ := (k.2 _ p k.1).unique (by rw [← Category.assoc,hg,hf]) (Category.comp_id _)
  exact ⟨⟨f,g,fg,gf⟩,hf,fun u hu => Iso.ext (hfu u.hom hu)⟩

end OMA.S_mo_428534
open OMA.S_mo_428534 in
theorem OMA.solution : type_of% @OMA.S_mo_428534.main := by
  exact ⟨detection,idem,fun X S q _ _ _ => fpqc X S q,OMA.S_mo_428534.compare⟩
