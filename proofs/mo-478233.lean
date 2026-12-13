import OMAStatements.S_mo_478233

/-!
# A straight path for the centre gives a road for the rim

Choose the centre abscissa by integrating the radial profile in the clockwise angle.
A quadratic Taylor bound and the corresponding arctangent estimate give strict
clearance even between distant parts of the road. Differentiate the energy law,
then eliminate angular acceleration from the reaction. The speed-dependent term
in the normal force is a square with positive coefficient. A comparison argument
in the time integral rules out infinitely many turns in finite time.
-/

namespace OMA.S_mo_478233
open Set Real

variable {r S : ℝ → ℝ}

lemma between (p : Profile r) (v u : ℝ) :
    |r v - r u| ≤ (1/2) * |v-u| := by
  simpa [Real.norm_eq_abs] using (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := r) (fun x _ => p.2.1 x) (C := 1/2)
    (fun x _ => by simpa [Real.norm_eq_abs] using (p.2.2 x).2.2) (mem_univ u) (mem_univ v)

lemma qbound (f d : ℝ → ℝ) (df : ∀ x, HasDerivAt f (d x) x) (u v : ℝ)
    (bd : ∀ x, |d x| ≤ |x-u|/2) :
    f v - f u ≤ (v-u)^2/4 := by
  let g (x : ℝ) := x^2 * (v-u)^2 / 4 - f (u + x * (v-u))
  let dg (x : ℝ) := x * (v-u)^2 / 2 - d (u + x*(v-u)) * (v-u)
  have hd (x : ℝ) : HasDerivAt g (dg x) x := by
    have a : HasDerivAt (fun y => u + y * (v-u)) (v-u) x := by
      simpa using (((hasDerivAt_id' x).mul_const (v-u)).const_add u)
    have e := (((((hasDerivAt_id' x).pow 2).mul_const ((v-u)^2)).div_const 4).sub
      ((df _).comp x a))
    unfold dg
    convert e using 1 <;> first | rfl | (norm_num; ring)
  have hg : MonotoneOn g (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt)
    intro x hx
    have hx' : 0 ≤ x := (interior_subset hx : x ∈ Icc (0:ℝ) 1).1
    have e := mul_le_mul_of_nonneg_right (bd (u+x*(v-u))) (abs_nonneg (v-u))
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hx', ← abs_mul] at e
    have e' : |v-u| * |v-u| = (v-u)^2 := by rw [← sq, sq_abs]
    unfold dg
    nlinarith only [(le_abs_self _).trans e, congrArg (fun y => x * y) e']
  have e := hg (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [g] at e
  linarith

lemma remainder (f d : ℝ → ℝ) (df : ∀ x, HasDerivAt f (d x) x) (u v : ℝ)
    (bd : ∀ x, |d x| ≤ |x-u|/2) :
    |f v - f u| ≤ (v-u)^2/4 := by
  apply abs_le'.mpr
  refine ⟨qbound f d df u v bd, ?_⟩
  have e := qbound (fun x => -f x) (fun x => -d x) (fun x => (df x).neg) u v
    (fun x => by rw [abs_neg]; exact bd x)
  linarith

lemma arcError (x : ℝ) : |arctan x - x| ≤ x^2/4 := by
  have e := remainder (fun y => arctan y - y) (fun y => 1/(1+y^2) - 1)
    (fun y => (hasDerivAt_arctan y).sub (hasDerivAt_id' y)) 0 x
  simp only [arctan_zero, sub_zero] at e
  apply e
  intro y
  have h : 0 < 1 + y^2 := by positivity
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ h]
    have H := mul_nonneg (abs_nonneg y) (sq_nonneg (|y|-1))
    nlinarith [sq_abs y, congrArg (fun x => |y| * x) (sq_abs y)]
  · rw [sub_le_iff_le_add, div_le_iff₀ h]
    nlinarith [mul_nonneg (abs_nonneg y) h.le, sq_nonneg y]

lemma shiftBounds (p : Profile r) (hs : ∀ x, HasDerivAt S (r x) x) {x y : ℝ} (hxy : x ≤ y) :
    y - x ≤ S y - S x ∧ S y - S x ≤ (3/2) * (y - x) := by
  have lo : Monotone (fun z => S z - z) :=
    monotone_of_hasDerivAt_nonneg (fun z => (hs z).sub (hasDerivAt_id' z))
      (fun z => sub_nonneg.mpr (p.2.2 z).1)
  have hi : Monotone (fun z => 3/2 * z - S z) :=
    monotone_of_hasDerivAt_nonneg (fun z => ((hasDerivAt_id' z).const_mul (3/2)).sub (hs z))
      (fun z => sub_nonneg.mpr (by simpa using (p.2.2 z).2.1))
  constructor <;> linarith [lo hxy, hi hxy]

end OMA.S_mo_478233

namespace OMA.S_mo_478233
open Real

lemma ell : Profile ellipse ∧ ellipse 0 ≠ ellipse (π/2) := by
  let d (x : ℝ) := 1 + sin x ^ 2
  have hd x : 1 ≤ d x := by unfold d; linarith [sq_nonneg (sin x)]
  have hp x : 0 < d x := by linarith [hd x]
  have de x : ellipse x ^ 2 = 2 / d x :=
    Real.sq_sqrt (div_nonneg (by norm_num) (hp x).le)
  have he x : 0 < ellipse x := Real.sqrt_pos.mpr (div_pos (by norm_num) (hp x))
  have D x : HasDerivAt ellipse (-2 * sin x * cos x / (d x ^ 2 * ellipse x)) x := by
    have H : HasDerivAt d (2*sin x*cos x) x := by
      simpa [d] using (((hasDerivAt_sin x).pow 2).const_add 1)
    have T : HasDerivAt (fun y => 2 / d y) ((0 * d x - 2 * (2*sin x*cos x)) / d x^2) x :=
      (hasDerivAt_const x (2:ℝ)).div H (hp x).ne'
    have e := T.sqrt (div_pos (by norm_num) (hp x)).ne'
    convert e using 1
    · rfl
    change _ = _ / (2 * ellipse x)
    ring
  refine ⟨⟨?_, fun x => (D x).differentiableAt, ?_⟩, ?_⟩
  · intro x
    simp [ellipse, sin_add_pi]
  · intro x
    have h1 := he x
    have h2 : 1 ≤ (ellipse x)^2 := by
      rw [de, le_div_iff₀ (hp x)]
      unfold d
      linarith [sin_sq_le_one x]
    have h3 : (ellipse x)^2 ≤ 2 := by
      rw [de, div_le_iff₀ (hp x)]
      linarith [hd x]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [(D x).deriv, abs_div, abs_of_pos (mul_pos (pow_pos (hp x) _) h1), div_le_iff₀ (by positivity)]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow (1/2 : ℝ), mul_pow (d x ^ 2), de]
    have e : (d x ^ 2)^2 * (2 / d x) = 2 * d x ^ 3 := by
      have hx := hp x
      field_simp
    rw [e]
    unfold d
    have h4 := congrArg (fun y => sin x ^ 2 * y) (sin_sq_add_cos_sq x)

    nlinarith only [h4, sq_nonneg (4*sin x^2-1), sq_nonneg (sin x), sq_nonneg (sin x^2),
      sq_nonneg (sin x^3)]
  · intro e
    have e' := congrArg (fun x : ℝ => x^2) e
    change ellipse 0 ^ 2 = ellipse (π/2)^2 at e'
    rw [de, de] at e'
    norm_num [d] at e'

end OMA.S_mo_478233

namespace OMA.S_mo_478233
open Real
variable {r S : ℝ → ℝ}

lemma outside (p : Profile r) (hs : ∀ x, HasDerivAt S (r x) x)
    (t s : ℝ) (hts : t ≠ s) :
    (S s - S t)^2 / 4 ≤ clearance r S t s ∧ 0 < clearance r S t s := by
  let x := S s - S t
  let y := x / r s
  let z := t + arctan y
  have hl : |s-t| ≤ |x| := by
    rcases le_total t s with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (shiftBounds p hs h).1.trans (le_abs_self x)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      unfold x
      rw [abs_sub_comm]
      exact (shiftBounds p hs h).1.trans (le_abs_self _)
  have hsq : (t-s)^2 ≤ x^2 := by
    rw [← sq_abs, abs_sub_comm]
    simpa only [sq_abs x] using pow_le_pow_left₀ (abs_nonneg _) hl 2
  have hp : 0 < r s := by linarith [(p.2.2 s).1]
  have hy : y^2 ≤ x^2 := by
    unfold y
    rw [div_pow]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ (p.2.2 s).1)
  have herror : |S t - r s * t - (S s - r s * s)| ≤ (t-s)^2/4 := by
    refine remainder (fun u => S u - r s * u) (fun u => r u - r s) ?_ s t ?_
    · intro u
      simpa only [mul_one, Pi.sub_apply] using!
        ((hs u).sub ((hasDerivAt_id' u).const_mul (r s)))
    · intro u
      linarith [between p u s]
  have hdiff : |t + y - s| ≤ (t-s)^2/4 := by
    have h : t + y - s = (S t - r s * t - (S s - r s * s)) / (-r s) := by
      unfold y x
      field_simp
      ring
    rw [h, abs_div, abs_neg, abs_of_pos hp]
    exact (div_le_self (abs_nonneg _) (p.2.2 s).1).trans herror
  have hz : |z-s| ≤ x^2/2 := by
    have h : z-s = (t+y-s)+(arctan y-y) := by unfold z; ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    linarith [arcError y]
  have hz' : r z - r s ≤ x^2/4 := by
    linarith [(le_abs_self _).trans (between p z s)]
  have hu := mul_le_mul_of_nonneg_right hz' (show 0 ≤ r z + r s by linarith [(p.2.2 z).1])
  have hw := mul_le_mul_of_nonneg_left (show r z + r s ≤ 3 by linarith [(p.2.2 z).2.1, (p.2.2 s).2.1])
    (sq_nonneg x)
  have bound : x^2 / 4 ≤ x^2 + r s ^ 2 - r z ^ 2 := by linarith
  have hh : 0 < |x| := lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hts))) hl
  exact ⟨bound, lt_of_lt_of_le (by nlinarith [sq_pos_of_pos hh, sq_abs x]) bound⟩

end OMA.S_mo_478233

namespace OMA.S_mo_478233
open Real Set

variable {r S : ℝ → ℝ}

lemma forces (p : Profile r) (hs : ∀ x, HasDerivAt S (r x) x)
    {a b I E t : ℝ} (ha : 0 < a) (hb : a ≤ b) (hab : b < 2*a) (hI : 0 < I)
    (hu : 0 < speedSq r S a I E t) :
    let u := speedSq r S a I E
    DifferentiableAt ℝ u t ∧ I * (deriv u t / 2) = -r t * reactionX r u a t ∧
    0 < deriv r t * reactionX r u a t + r t * b ∧
    0 < a * r t + b * deriv r t := by
  let u := speedSq r S a I E
  let w := fun x => I + r x ^ 2
  have hw x : 0 < w x := by unfold w; positivity
  have du : DifferentiableAt ℝ u t :=
    (differentiableAt_const _ |>.mul
      (differentiableAt_const _ |>.add ((hs t).differentiableAt.const_mul a))).div
      (differentiableAt_const _ |>.add ((p.2.1 t).pow 2)) (hw t).ne'
  have eq : u * w = fun x => 2 * (E + a * S x) := by
    funext x
    exact div_mul_cancel₀ _ (hw x).ne'
  have dw : HasDerivAt w (2 * r t * deriv r t) t := by
    simpa [w] using (((p.2.1 t).hasDerivAt.pow 2).const_add I)
  have h := du.hasDerivAt.mul dw
  rw [eq] at h
  have hd := h.unique ((((hs t).const_mul a).const_add E).const_mul 2)
  unfold w at hd
  have ht : I * (deriv u t / 2) = -r t * reactionX r u a t := by
    unfold reactionX
    linarith
  have pos : 0 < b := ha.trans_le hb
  obtain ⟨lo,_,der⟩ := p.2.2 t
  refine ⟨du, ht, ?_, ?_⟩
  · have rel : w t * reactionX r u a t = I * (deriv r t * u t - a) := by
      unfold w reactionX at *
      linarith [congrArg (fun z => r t * z) ht]
    have big : 0 < b * r t - a * deriv r t := by
      nlinarith [(abs_le.mp der).2]
    have pu : 0 < u t := hu
    apply pos_of_mul_pos_right _ (hw t).le
    rw [mul_add, mul_left_comm _ (deriv r t), rel]
    unfold w
    have rt : 0 < r t := by linarith
    linarith only [mul_pos hI big, mul_nonneg (mul_nonneg hI.le (sq_nonneg (deriv r t))) pu.le,
      mul_pos (pow_pos rt 3) pos]
  · nlinarith [(abs_le.mp der).1]

end OMA.S_mo_478233

namespace OMA.S_mo_478233
open Real Set

lemma primitiveOf (f : ℝ → ℝ) (h : Continuous f) :
    ∃ F : ℝ → ℝ, F 0 = 0 ∧ ∀ x, HasDerivAt F (f x) x := by
  refine ⟨fun x => ∫ t in (0 : ℝ)..x, f t, by simp, fun x => ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurable.stronglyMeasurableAtFilter) h.continuousAt

lemma clock (u : ℝ → ℝ) (hc : Continuous u) (hu : ∀ x ≥ 0, 0 < u x)
    (C : ℝ) (hC : 0 < C) (big : ∀ x ≥ 0, u x ≤ C * (1 + x)) :
    ∃ T : ℝ ≃o ℝ, clockLaw u T := by
  let f (x : ℝ) := 1 / √(u (max x 0))
  have hf : Continuous f :=
    continuous_const.div (hc.comp (continuous_id.max continuous_const)).sqrt
      (fun x => (Real.sqrt_pos.mpr (hu _ (le_max_right x 0))).ne')
  obtain ⟨T, h0, hd⟩ := primitiveOf f hf
  have hm : StrictMono T := by
    apply strictMono_of_deriv_pos
    intro x
    rw [(hd x).deriv]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr (hu _ (le_max_right x 0)))
  have far (B : ℝ) : ∃ t ≥ 0, B < T t := by
    let t := 2 * C * B^2 + 2
    have ht : 1 < t := by unfold t; nlinarith [mul_nonneg hC.le (sq_nonneg B)]
    have pt : 0 < t := by linarith
    refine ⟨t, pt.le, ?_⟩
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope T f pt
      (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
    unfold f at he
    rw [max_eq_left hy.1.le, h0, sub_zero, sub_zero, div_eq_div_iff
      (Real.sqrt_pos.mpr (hu _ hy.1.le)).ne' pt.ne', one_mul] at he
    have h1 : u y ≤ C * (2*t) := (big y hy.1.le).trans
      (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hC.le)
    have h2 : B^2 * u y < t^2 := calc
      _ ≤ B^2 * (C * (2*t)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = (t-2)*t := by unfold t; ring
      _ < _ := by nlinarith
    rw [he, mul_pow, Real.sq_sqrt (hu _ hy.1.le).le] at h2
    have hpos := hm pt
    rw [h0] at hpos
    nlinarith [lt_of_mul_lt_mul_right h2 (hu _ hy.1.le).le]


  have sur (B : ℝ) : ∃ t, T t = B := by
    have hp : 0 < √(u 0) := Real.sqrt_pos.mpr (hu 0 le_rfl)
    let z := min (B*√(u 0)) 0 - 1
    have hz : z < 0 := by dsimp [z]; linarith [min_le_right (B*√(u 0)) (0:ℝ)]
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope T f hz
      (fun v _ => (hd v).continuousAt.continuousWithinAt) (fun v _ => hd v)
    unfold f at he
    rw [max_eq_right hy.2.le,h0,div_eq_div_iff hp.ne' (by linarith : 0-z≠0)] at he
    have lt : T z < B := by
      apply lt_of_mul_lt_mul_right _ hp.le
      dsimp [z] at *
      nlinarith [min_le_left (B*√(u 0)) (0:ℝ)]
    obtain ⟨w,hw,up⟩ := far B
    obtain ⟨v,_,e⟩ := intermediate_value_Icc (hz.le.trans hw)
      (f:=T) (fun x _ => (hd x).continuousAt.continuousWithinAt) (show B ∈ Icc (T z) (T w) from ⟨lt.le,up.le⟩)
    exact ⟨v,e⟩
  exact ⟨hm.orderIsoOfSurjective T sur,h0,fun t ht => by
    change HasDerivAt T _ _
    simpa [f,max_eq_left ht] using hd t⟩

end OMA.S_mo_478233

namespace OMA.S_mo_478233
open Real Set
noncomputable section
variable {r S : ℝ → ℝ} {a b I E E' : ℝ}

lemma existsAngle {u : ℝ → ℝ} {T : ℝ ≃o ℝ} (t : clockLaw u T) {s : ℝ} (h : 0≤s) :
    0 ≤ T.symm s := T.le_iff_le.mp (by rw [t.1,T.apply_symm_apply];exact h)

lemma realMotion (p : Profile r) (hs : ∀ t, HasDerivAt S (r t) t) (ha : 0<a)
    (hb : a ≤ b) (hab : b < 2*a) (hI : 0<I)
    (hu : ∀ t ≥ 0, 0 < speedSq r S a I E t) (T : ℝ ≃o ℝ)
    (law : clockLaw (speedSq r S a I E) T) : motion r S a b I E T := by
  let u := speedSq r S a I E
  let θ := T.symm
  let ω := fun t => √(u (θ t))
  refine ⟨law,?_⟩
  intro s h
  let x := θ s
  have hx : 0 ≤ x := existsAngle law h
  have e : 0 < u x := hu x hx
  have w : 0 < ω s := sqrt_pos.mpr e
  obtain ⟨diff,tq,norm,dn⟩ := forces p hs ha hb hab hI (hu _ hx)
  have d : HasDerivAt θ (ω s) s := by
    have v := HasDerivAt.of_local_left_inverse (g:=θ) (f:=T) (a:=s) θ.continuous.continuousAt
      (law.2 x hx) (one_div_ne_zero (sqrt_pos.mpr e).ne')
      (Filter.Eventually.of_forall fun t => T.apply_symm_apply t)
    simpa only [one_div,inv_inv] using v
  have dx : HasDerivAt (fun t => S (θ t)) (r x * ω s) s := (hs x).comp s d
  have da : HasDerivAt ω (deriv u x / 2) s := by
    have v := ((diff.hasDerivAt.comp s d).sqrt e.ne')
    have eq : deriv u x * ω s / (2*ω s) = deriv u x / 2 := by field_simp
    exact eq ▸ v
  have dV : HasDerivAt (fun t => r (θ t)*ω t) (a+reactionX r u a x) s := by
    have v := ((p.2.1 x).hasDerivAt.comp s d).fun_mul da
    suffices e' : deriv r x * ω s * ω s + r x * (deriv u x / 2) = a+reactionX r u a x by
      rw [←e'];exact v
    rw [mul_assoc,show ω s * ω s = u x from Real.mul_self_sqrt e.le]
    unfold reactionX;ring
  have dk : HasDerivAt (fun t => x-θ t) (-ω s) s := d.const_sub _
  refine ⟨hx,w,d,dx,dV,?_,?_,?_,?_,?_,norm,dn⟩
  · rw [show deriv ω s = _ from da.deriv]
    exact tq
  · simp [wheelX]
  · simp [wheelY]
  · have k := dx.fun_add (dk.sin.const_mul (r x))
    have eq : r x*ω s + r x*(cos (x-θ s)* -ω s) = 0 := by simp [x]
    rw [show (0:ℝ) = _ from eq.symm]
    exact k
  · have k := dk.cos.const_mul (-r x)
    have eq : -r x * (-sin (x-θ s)* -ω s) = 0 := by simp [x]
    rw [show (0:ℝ) = _ from eq.symm]
    exact k
end
end OMA.S_mo_478233

namespace OMA.S_mo_478233
open Real Set
noncomputable section
variable {r S : ℝ → ℝ} {a I E E' : ℝ}

lemma compareClock {f g df dg : ℝ → ℝ} (fz : f 0 = 0) (gz : g 0 = 0)
    (F : ∀ x ≥ 0, HasDerivAt f (df x) x) (G : ∀ x ≥ 0, HasDerivAt g (dg x) x)
    (le : ∀ x ≥ 0, df x ≤ dg x) (y : ℝ) (hy : 0≤y) : f y ≤ g y := by
  have m : MonotoneOn (g-f) (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun x hx => ((G x hx).sub (F x hx)).continuousAt.continuousWithinAt)
      (fun x hx => ((G x (interior_subset hx)).sub
        (F x (interior_subset hx))).hasDerivWithinAt)
    exact fun x hx => sub_nonneg.mpr (le x (interior_subset hx))
  have t := m (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hy) hy
  simpa [fz,gz] using t

lemma gapBound {u : ℝ → ℝ} {T : ℝ ≃o ℝ} (law : clockLaw u T)
    (pos : ∀ t ≥ 0, 0 < u t) {C : ℝ} (hC : 0 < C)
    (big : ∀ t ≥ 0, u t ≤ C*(1+t)) {x y : ℝ} (nx : 0≤x) (le : x ≤ y) :
    y-x ≤ (T y - T x)*√(C*(1+y)) := by
  rcases le.eq_or_lt with rfl|lt
  · simp
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope T (fun t => 1/√(u t)) lt
    (fun _ _ => T.continuous.continuousOn _ ‹_›)
    (fun z hz => law.2 z (nx.trans hz.1.le))
  have k := nx.trans hz.1.le
  rw [div_eq_div_iff (sqrt_pos.mpr (pos z k)).ne' (sub_pos.mpr lt).ne',one_mul] at e
  calc
    _ = _ := e
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      ((big _ k).trans (by nlinarith [hz.2]))) (sub_nonneg.mpr (T.monotone lt.le))

lemma separation (p : Profile r) (hs : ∀ t, HasDerivAt S (r t) t) (s0 : S 0=0)
    (ha : 0<a) (hI : 0<I) (hE : 0<E) (h : E ≤ E') {T V : ℝ ≃o ℝ}
    (law : clockLaw (speedSq r S a I E) T) (law' : clockLaw (speedSq r S a I E') V)
    (s : ℝ) (ns : 0 ≤ s) :
    T.symm s ≤ V.symm s ∧ E*(V.symm s - T.symm s) ≤ (E'-E)*s*(1+(2*E'+3*a)*(1+s)) := by
  let u := speedSq r S a I E
  let v := speedSq r S a I E'
  let C := 2*E'+3*a
  have ep := hE.trans_le h
  have cp : 0<C := by unfold C;positivity
  have sb (t : ℝ) (ht : 0 ≤ t) : 0 ≤ S t ∧ S t ≤ 3/2 * t := by
    have l := shiftBounds p hs ht
    rw [s0,sub_zero,sub_zero] at l
    exact ⟨ht.trans l.1,l.2⟩
  have den (t : ℝ) : 1 ≤ I+r t^2 := by linarith [one_le_pow₀ (p.2.2 t).1 (n:=2)]
  have u0 (t) (ht : 0 ≤ t) : 0 < u t := by
    unfold u speedSq
    have := (sb t ht).1
    positivity
  have uv (t) : u t ≤ v t := by
    apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ I+r t^2)
    linarith
  have v0 (t) (ht : 0≤t) : 0 < v t := (u0 _ ht).trans_le (uv _)
  have high (t) (ht : 0 ≤ t) : v t ≤ C*(1+t) := by
    have b := sb t ht
    unfold v speedSq C
    exact (div_le_self (by have := b.1;positivity) (den t)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left b.2 ha.le, mul_nonneg ep.le ht])
  let x := T.symm s
  let y := V.symm s
  have nx : 0≤x := existsAngle law ns
  have ny : 0≤y := existsAngle law' ns
  have tx : T x = s := T.apply_symm_apply s
  have vy : V y = s := V.apply_symm_apply s
  have xy : x ≤ y := by
    apply V.le_iff_le.mp
    rw [vy,←tx]
    apply compareClock law'.1 law.1 law'.2 law.2 _ x nx
    exact fun z hz => one_div_le_one_div_of_le (sqrt_pos.mpr (u0 z hz)) (sqrt_le_sqrt (uv z))
  have bound (t) (ht : 0≤t) : E * (1/√(u t)) ≤ E' * (1/√(v t)) := by
    have uz := u0 t ht
    have vz := v0 t ht
    rw [← mul_div_assoc,← mul_div_assoc,mul_one,mul_one,
      div_le_div_iff₀ (sqrt_pos.mpr uz) (sqrt_pos.mpr vz)]
    have a0 := mul_nonneg ha.le (sb t ht).1
    have z : E^2 * v t ≤ E'^2 * u t := by
      unfold u v speedSq
      rw [← mul_div_assoc,← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have one := mul_nonneg (mul_pos hE ep).le (sub_nonneg.mpr h)
      have two := mul_nonneg a0 (sub_nonneg.mpr (pow_le_pow_left₀ hE.le h 2))
      linarith
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,mul_pow,sq_sqrt uz.le,sq_sqrt vz.le]
  have lower := compareClock (f:=fun z => E*T z) (g:=fun z => E'*V z)
    (df:=fun z => E*(1/√(u z))) (dg:=fun z => E'*(1/√(v z)))
    (by simp [law.1]) (by simp [law'.1]) (fun z hz => (law.2 _ hz).const_mul E)
    (fun z hz => (law'.2 _ hz).const_mul E') bound x nx
  have cmp := compareClock law'.1 law.1 law'.2 law.2
    (fun z hz => one_div_le_one_div_of_le (sqrt_pos.mpr (u0 z hz)) (sqrt_le_sqrt (uv z))) x nx
  let R := √(C*(1+y))
  have rp : 0 < R := by unfold R;positivity
  have hR : R^2 = C*(1+y) := Real.sq_sqrt (by positivity)
  have yup := gapBound law' v0 cp high le_rfl ny
  rw [law'.1,vy,sub_zero,sub_zero] at yup
  have rup : R ≤ 1+C*(1+s) := by
    change y ≤ s*R at yup
    by_contra! gt
    nlinarith [mul_le_mul_of_nonneg_left yup cp.le,
      mul_lt_mul_of_pos_right gt rp, mul_pos cp (show 0 < R-1 by nlinarith)]
  rw [tx] at lower cmp
  have dt : E*(V y - V x) ≤ (E'-E)*s := by
    rw [vy]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr cmp)]
  refine ⟨xy,?_⟩
  calc
    E*(y-x) ≤ E*((V y - V x)*R) := mul_le_mul_of_nonneg_left (gapBound law' v0 cp high nx xy) hE.le
    _ = E*(V y - V x)*R := by ring
    _ ≤ _ := mul_le_mul dt rup rp.le (mul_nonneg (sub_nonneg.mpr h) ns)
end
end OMA.S_mo_478233

open OMA.S_mo_478233 Real

theorem OMA.solution : type_of% @OMA.S_mo_478233.main := by
  refine ⟨ell,?_,?_⟩
  · intro t
    have e := sin_sq_add_cos_sq t
    simp only [ellipse,mul_pow,sq_sqrt (by positivity : 0 ≤ 2 / (1 + sin t ^ 2))]
    field_simp
    linarith
  intro r p
  obtain ⟨S, s0, hs⟩ := primitiveOf r p.2.1.continuous
  refine ⟨S, s0, hs, outside p hs, ?_⟩
  intro a b I E ha hb hab hI hE
  let u := speedSq r S a I E
  have denom t : 1 ≤ I + r t ^ 2 := by
    linarith [one_le_pow₀ (p.2.2 t).1 (n := 2)]
  have pos t : 0 < I + r t ^ 2 := by linarith [denom t]
  have sb (t : ℝ) (ht : 0 ≤ t) : 0 ≤ S t ∧ S t ≤ 3/2 * t := by
    have h := shiftBounds p hs ht
    rw [s0, sub_zero, sub_zero] at h
    exact ⟨ht.trans h.1, h.2⟩
  have hu (t : ℝ) (ht : 0 ≤ t) : 0 < u t := by
    unfold u speedSq
    have ht' := (sb t ht).1
    positivity
  suffices ex : ∃ T : ℝ ≃o ℝ, clockLaw u T by
    obtain ⟨T,law⟩ := ex
    exact ⟨T,realMotion p hs ha hb hab hI hu T law,
      fun E' h T' law' => separation p hs s0 ha hI hE h law law'⟩
  · have cont : Continuous S := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
    have hc : Continuous u := by
      exact (continuous_const.mul (continuous_const.add (continuous_const.mul cont))).div
        (continuous_const.add (p.2.1.continuous.pow 2)) (fun t => (pos t).ne')
    apply clock u hc hu (2*E + 3*a) (by positivity)
    intro t ht
    unfold u speedSq
    obtain ⟨l, h⟩ := sb t ht
    exact (div_le_self (by positivity) (denom t)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left h ha.le, mul_nonneg hE.le ht])
