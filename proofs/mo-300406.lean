import OMAStatements.S_mo_300406
import Mathlib

namespace OMA.S_mo_300406
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {X Y S U : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S} {p : U ⟶ S}

lemma agreePairs {v : pullback x p ⟶ pullback y p} (h : agrees x y p v)
    {W : Scheme.{0}} (a b : W ⟶ pullback x p)
    (eq : a ≫ pullback.fst x p = b ≫ pullback.fst x p) :
    a ≫ v ≫ pullback.fst y p = b ≫ v ≫ pullback.fst y p := by
  unfold agrees at h
  simpa only [pullback.lift_fst_assoc,pullback.lift_snd_assoc] using
    congrArg (fun g => pullback.lift a b eq ≫ g) h

lemma inverseBase {v : pullback x p ≅ pullback y p}
    (h : v.hom ≫ pullback.snd y p = pullback.snd x p) :
    v.inv ≫ pullback.snd x p = pullback.snd y p := by
  rw [← h, Iso.inv_hom_id_assoc]

lemma invAgrees {v : pullback x p ≅ pullback y p}
    (hv : v.hom ≫ pullback.snd y p = pullback.snd x p)
    (h : agrees x y p v.hom)
    {W : Scheme.{0}} (a b : W ⟶ pullback y p)
    (eq : a ≫ pullback.fst y p = b ≫ pullback.fst y p) :
    a ≫ v.inv ≫ pullback.fst x p = b ≫ v.inv ≫ pullback.fst x p := by
  have join : (a ≫ v.inv ≫ pullback.fst x p) ≫ x = (b ≫ pullback.snd y p) ≫ p := by
    rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc v.inv,inverseBase hv,
      ← pullback.condition,← Category.assoc,eq,Category.assoc,Category.assoc,pullback.condition]
  let c := pullback.lift (a ≫ v.inv ≫ pullback.fst x p) (b ≫ pullback.snd y p) join
  have ec : (a ≫ v.inv) ≫ pullback.fst x p = c ≫ pullback.fst x p := by rw [Category.assoc];exact (pullback.lift_fst _ _ _).symm
  have cb : c ≫ v.hom = b := by
    apply pullback.hom_ext
    · rw [Category.assoc,← agreePairs h _ _ ec]
      simp [eq]
    · rw [Category.assoc,hv]
      exact pullback.lift_snd _ _ _
  calc
    _ = c ≫ pullback.fst x p := (pullback.lift_fst _ _ _).symm
    _ = (c ≫ v.hom) ≫ v.inv ≫ pullback.fst x p := by simp
    _ = _ := by rw [cb]

variable [Flat p] [Surjective p] [QuasiCompact p]
lemma recover {v : pullback x p ≅ pullback y p}
    (hv : v.hom ≫ pullback.snd y p = pullback.snd x p)
    (h : agrees x y p v.hom) :
    ∃! a, recovers x y p v a := by
  let f := EffectiveEpi.desc (pullback.fst x p) (v.hom ≫ pullback.fst y p) (fun _ _ => agreePairs h _ _)
  let g := EffectiveEpi.desc (pullback.fst y p) (v.inv ≫ pullback.fst x p) (fun _ _ => invAgrees hv h _ _)
  have hf : pullback.fst x p ≫ f = v.hom ≫ pullback.fst y p := EffectiveEpi.fac _ _ _
  have hg : pullback.fst y p ≫ g = v.inv ≫ pullback.fst x p := EffectiveEpi.fac _ _ _
  have fg : f ≫ g = 𝟙 X := by
    rw [← cancel_epi (pullback.fst x p),← Category.assoc,hf,Category.assoc,hg]
    simp
  have gf : g ≫ f = 𝟙 Y := by
    rw [← cancel_epi (pullback.fst y p),← Category.assoc,hg,Category.assoc,hf]
    simp
  have fy : f ≫ y = x := by
    rw [← cancel_epi (pullback.fst x p),← Category.assoc,hf,Category.assoc,
      pullback.condition,← Category.assoc,hv,pullback.condition]
  refine ⟨⟨f,g,fg,gf⟩,⟨fy,hf,hg⟩,?_⟩
  intro a ha
  apply Iso.ext
  exact (cancel_epi (pullback.fst x p)).mp (ha.2.1.trans hf.symm)

end
end OMA.S_mo_300406

namespace OMA.S_mo_300406
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
variable {X Y S U : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S} {p : U ⟶ S}

def liftGround (x : X ⟶ S) (y : Y ⟶ S) (p : U ⟶ S)
    (a : X ≅ Y) (ha : a.hom ≫ y = x) : pullback x p ≅ pullback y p where
  hom := pullback.lift (pullback.fst x p ≫ a.hom) (pullback.snd x p)
    (by rw [Category.assoc,ha,pullback.condition])
  inv := pullback.lift (pullback.fst y p ≫ a.inv) (pullback.snd y p)
    (by rw [Category.assoc,← ha,Iso.inv_hom_id_assoc,pullback.condition])
  hom_inv_id := by apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd,pullback.lift_fst_assoc]
  inv_hom_id := by apply pullback.hom_ext <;> simp [pullback.lift_fst, pullback.lift_snd,pullback.lift_fst_assoc]

lemma fromGround (θ : pullback x p ≅ pullback y p)
    (hθ : θ.hom ≫ pullback.snd y p = pullback.snd x p)
    (a : X ≅ Y) (ha : a.hom ≫ y = x) :
    ∃! b, test x y p θ b ∧ recovers x y p (b ≪≫ θ) a := by
  let e := liftGround x y p a ha
  have e₁ : e.hom ≫ pullback.fst y p = pullback.fst x p ≫ a.hom :=
    pullback.lift_fst _ _ _
  have e₂ : e.hom ≫ pullback.snd y p = pullback.snd x p := pullback.lift_snd _ _ _
  have e₃ : e.inv ≫ pullback.fst x p = pullback.fst y p ≫ a.inv :=
    pullback.lift_fst _ _ _
  have e₄ : agrees x y p e.hom := by
    unfold agrees
    rw [e₁,← Category.assoc,pullback.condition,Category.assoc]
  let b := e ≪≫ θ.symm
  have h : b ≪≫ θ = e := by simp [b]
  have hbase : b.hom ≫ pullback.snd x p = pullback.snd x p := by
    change (e.hom ≫ θ.inv) ≫ pullback.snd x p = _
    rw [Category.assoc,inverseBase hθ,e₂]
  refine ⟨b,⟨⟨hbase,?_⟩,?_⟩,?_⟩
  · change agrees x y p (b ≪≫ θ).hom
    rw [h]; exact e₄
  · rw [h]; exact ⟨ha,e₁.symm,e₃.symm⟩
  · rintro u ⟨⟨hu,_⟩,_,eq,_⟩
    apply Iso.ext
    apply (cancel_mono θ.hom).mp
    change (u ≪≫ θ).hom = (b ≪≫ θ).hom
    rw [h]
    apply pullback.hom_ext
    · exact eq.symm.trans e₁.symm
    · change (u.hom ≫ θ.hom) ≫ _ = _
      rw [Category.assoc,hθ,hu,e₂]

lemma descendCriterion (x : X ⟶ S) (y : Y ⟶ S) (p : U ⟶ S)
    [Flat p] [Surjective p] [QuasiCompact p] : criterion x y p := by
  intro θ hθ
  have all (b) (hb : test x y p θ b) : ∃! a, recovers x y p (b ≪≫ θ) a :=
    recover (by change (b.hom ≫ θ.hom) ≫ _ = _; rw [Category.assoc,hθ,hb.1]) hb.2
  refine ⟨⟨?_,?_⟩,all,fromGround θ hθ⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb,_⟩ := fromGround θ hθ a ha
    exact ⟨b,hb.1⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,ha,_⟩ := all b hb
    exact ⟨a,ha.1⟩
end
end OMA.S_mo_300406

theorem OMA.solution : type_of% @OMA.S_mo_300406.main := by
  intro k K _ _ _ E₁ E₂ E₃ E₄ f₁ f₂ f₃ f₄
  exact OMA.S_mo_300406.descendCriterion _ _ _
