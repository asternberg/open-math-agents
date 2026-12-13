import OMAStatements.S_mo_240314

namespace OMA.S_mo_240314

lemma descent {a b c t : ℤ} (ta : a < (t+1)^2) (ht : 0<t)
    (x y u v : ℤ) (hx : t<x) (hy : 0≤y) (xy : y<x)
    (hv : v ≠ 0) (opp : u*v≤0) (inv : x*|v|+y*|u|=a)
    (du : a ∣ u*b-x*c) (dv : a ∣ v*b-y*c) :
    ∃ n : ℕ, ∃ p q : ℤ, Walk t x y u v n p q ∧ 3^n ≤ (x+y)*2^n ∧
      p ≠ 0 ∧ |p| ≤ t ∧ |q| ≤ t ∧ a ∣ p*b-q*c := by
  by_cases e : y ≤ t
  · refine ⟨0,v,y,.stop _ _ _ _ e,by simp;omega,hv,?_,by rwa [abs_of_nonneg hy],dv⟩
    by_contra! h
    have l := mul_le_mul (show t+1 ≤ x by omega) (show t+1 ≤ |v| by omega)
      (by omega) (by omega)
    nlinarith [mul_nonneg hy (abs_nonneg u)]
  let d := x/y
  let r := x%y
  have hr : 0 ≤ r := Int.emod_nonneg x (by omega)
  have lt : r < y := Int.emod_lt_of_pos _ (by omega)
  have eq : r + y*d = x := Int.emod_add_mul_ediv x y
  have pd : 0<d := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hy h
    omega
  have o : v*(u-d*v) < 0 := by nlinarith [mul_pos pd (sq_pos_of_ne_zero hv)]
  have sz : |u-d*v| = |u|+d*|v| := by
    rcases lt_or_gt_of_ne hv with l|l
    · have z : 0≤u := le_of_not_gt fun m => opp.not_gt (mul_pos_of_neg_of_neg m l)
      rw [abs_of_nonneg (sub_nonneg.mpr ((mul_neg_of_pos_of_neg pd l).le.trans z)),
        abs_of_nonneg z,abs_of_neg l]
      ring
    · have z : u≤0 := le_of_not_gt fun m => opp.not_gt (mul_pos m l)
      rw [abs_of_nonpos (sub_nonpos.mpr (z.trans (mul_pos pd l).le)),
        abs_of_nonpos z,abs_of_pos l]
      ring
  have dc : a ∣ (u-d*v)*b-r*c := by
    rw [show (u-d*v)*b-r*c = (u*b-x*c)-d*(v*b-y*c) by linear_combination -c*eq]
    exact dvd_sub du (dvd_mul_of_dvd_right dv d)
  have inv' : y*|u-d*v|+r*|v|=a := by
    rw [sz]; linear_combination inv + |v| * eq
  obtain ⟨n,p,q,h,k,rest⟩ := descent ta ht y r v (u-d*v) (by omega) hr lt
    (right_ne_zero_of_mul o.ne) o.le inv' dv dc
  refine ⟨n+1,p,q,.more _ _ _ _ n _ _ (by omega) h,?_,rest⟩
  have z : 3*(y+r) ≤ 2*(x+y) := by
    have := mul_le_mul_of_nonneg_left (show 1≤d by omega) hy
    nlinarith
  rw [pow_succ,pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right z (by positivity : (0:ℤ) ≤ 2^n)]
termination_by x.toNat
decreasing_by omega

lemma build {a b c t : ℤ} (ha : 0<a) (ht : 0<t) (ta : a < (t+1)^2) :
    ∃ p q : ℤ, built a b c t p q ∧ (p ≠ 0 ∨ q ≠ 0) ∧ |p| ≤ t ∧ |q| ≤ t ∧
      a ∣ p*b-q*c := by
  let d : ℤ := a.gcd c
  have hd : 0 < d := by unfold d; exact_mod_cast Int.gcd_pos_of_ne_zero_left c ha.ne'
  let x := a/d
  have ex : x*d=a := Int.ediv_mul_cancel (Int.gcd_dvd_left a c)
  have xu : 0<x := by
    by_contra! h
    exact ha.not_ge (ex ▸ mul_nonpos_of_nonpos_of_nonneg h hd.le)
  have dx : a ∣ 0*b-x*c := by
    obtain ⟨j,hj⟩ : d ∣ c := Int.gcd_dvd_right a c
    exact ⟨-j,by rw [hj];linear_combination -j*ex⟩
  by_cases xt : x ≤ t
  · exact ⟨0,x,by unfold built;exact (if_pos xt).symm ▸ And.intro rfl rfl,
      Or.inr xu.ne',by simp [ht.le],by rwa [abs_of_pos xu],dx⟩
  let z := b*a.gcdB c
  have dv : a ∣ d*b - z%x*c := by
    have eq := Int.emod_add_mul_ediv z x
    have h : d = a*a.gcdA c + c*a.gcdB c := Int.gcd_eq_gcd_ab a c
    obtain ⟨j,hj⟩ : d ∣ c := Int.gcd_dvd_right a c
    refine ⟨a.gcdA c*b+(z/x)*j,?_⟩
    have ez : z = b*a.gcdB c := rfl
    linear_combination b*h - c*eq - c*ez + (z/x)*(x*hj + j*ex)
  obtain ⟨n,p,q,w,k,nz,l,r,dd⟩ := descent ta ht x (z%x) 0 d (by omega)
    (Int.emod_nonneg _ xu.ne') (Int.emod_lt_of_pos _ xu) hd.ne' (by simp)
    (by simpa [abs_of_pos hd] using ex) dx dv
  refine ⟨p,q,?_,Or.inl nz,l,r,dd⟩
  unfold built
  dsimp only
  rw [if_neg xt]
  exact ⟨n,w,k.trans (mul_le_mul_of_nonneg_right (show x+z%x ≤ 2*x by have := Int.emod_lt_of_pos z xu;omega)
    (by positivity))⟩
end OMA.S_mo_240314

namespace OMA.S_mo_240314
variable {a b c M t s p q : ℤ}

lemma bez (a b c : ℤ) :
    let d : ℤ := a.gcd c
    (d.gcd b : ℤ) = (a.gcdA c*d.gcdA b)*a + (a.gcdB c*d.gcdA b)*c + d.gcdB b*b := by
  intro d
  have e : d = a*a.gcdA c + c*a.gcdB c := Int.gcd_eq_gcd_ab a c
  rw [Int.gcd_eq_gcd_ab d b]
  linear_combination d.gcdA b*e

lemma line (ha : 0<a) (ht : 0<t) (hs : 0<s) (lo : t^2 ≤ a)
    (hp : |p| ≤ t) (hq : |q| ≤ t) (div : a ∣ p*b-q*c) :
    let g : ℤ := (a.gcd c : ℤ).gcd b
    ∀ x y, sol a b c M t s x y → ∃ j : ℤ, |j| ≤ 2*s*g+1 ∧
          g*(p*x+q*y) = rem a b c M p q + j*a := by
  intro g x y h
  obtain ⟨x0,x1,y0,y1,rfl⟩ := h
  let d : ℤ := a.gcd c
  let u := a.gcdA c*d.gcdA b
  let v := a.gcdB c*d.gcdA b
  let w := d.gcdB b
  let z := p*v+q*w
  let r := (a*x*y+c*x+b*y)*z
  have eg : g = u*a + v*c + w*b := bez a b c
  have eq : rem a b c ((a*x+b)*(a*y+c)) p q = r%a := by
    unfold rem
    rw [show (a*x+b)*(a*y+c)-b*c = a*(a*x*y+c*x+b*y) by ring,Int.mul_ediv_cancel_left _ ha.ne']
  obtain ⟨k,hk⟩ := div
  have e : g*(p*x+q*y) = r%a + (r/a + u*(p*x+q*y) - z*x*y + k*(w*x-v*y))*a := by
    have er := Int.emod_add_mul_ediv r a
    rw [eg]
    unfold r z at *
    linear_combination -er + (w*x-v*y)*hk
  rw [eq]
  refine ⟨_,?_,e⟩
  have ng : 0≤g := Int.natCast_nonneg _
  have l : |p*x+q*y| ≤ 2*s*a := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg x0,abs_of_nonneg y0]
    have l1 := mul_le_mul hp x1 x0 ht.le
    have l2 := mul_le_mul hq y1 y0 ht.le
    nlinarith [mul_le_mul_of_nonneg_left lo hs.le]
  have l' : |g*(p*x+q*y)| ≤ g*(2*s*a) := by
    rw [abs_mul,abs_of_nonneg ng]
    exact mul_le_mul_of_nonneg_left l ng
  have nb := Int.emod_nonneg r ha.ne'
  have sb := Int.emod_lt_of_pos r ha
  obtain ⟨minus,plus⟩ := abs_le.mp l'
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ ha <;> nlinarith

lemma pair (ha : 0<a) (hb : 0<b) {x y X Y : ℤ}
    (f : sol a b c M t s x y) (g : sol a b c M t s X Y) (h : p*x+q*y=p*X+q*Y) :
    x = X ∧ y = Y ∨ p*(a*x+b)*(a*X+b)=q*M := by
  obtain ⟨u,_,_,_,e⟩ := f
  obtain ⟨_,_,_,_,e'⟩ := g
  by_cases d : x = X
  · left
    subst X
    have he := mul_left_cancel₀ (by positivity : a*x+b ≠ 0) (e.trans e'.symm)
    exact ⟨rfl,mul_left_cancel₀ ha.ne' (add_right_cancel he)⟩
  right
  apply mul_left_cancel₀ (sub_ne_zero.mpr d)
  have ee : (y-Y)*(a*x+b)*(a*X+b) = -(x-X)*M := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination (a*X+b)*e - (a*x+b)*e'
  linear_combination (a*x+b)*(a*X+b)*h - q*ee

lemma triple (ha : 0<a) (hb : 0<b) (hm : 0<M) (nz : p ≠ 0 ∨ q ≠ 0)
    {x y X Y z w : ℤ} (f : sol a b c M t s x y) (g : sol a b c M t s X Y)
    (j : sol a b c M t s z w) (h : p*x+q*y = p*X+q*Y) (l : p*x+q*y = p*z+q*w) :
    (x,y) = (X,Y) ∨ (x,y) = (z,w) ∨ (X,Y) = (z,w) := by
  rcases pair ha hb f g h with e|e
  · exact Or.inl (Prod.ext e.1 e.2)
  rcases pair ha hb f j l with e'|e'
  · exact Or.inr (Or.inl (Prod.ext e'.1 e'.2))
  have np : p ≠ 0 := by
    intro hp
    rw [hp,zero_mul,zero_mul] at e
    exact (mul_ne_zero (nz.resolve_left (not_not.mpr hp)) hm.ne') e.symm
  have hx := f.1
  have hu := mul_left_cancel₀ (by positivity : p*(a*x+b) ≠ 0) (e.trans e'.symm)
  have eq := mul_left_cancel₀ ha.ne' (add_right_cancel hu)
  subst z
  have hX := g.1
  have eY := mul_left_cancel₀ (by positivity : a*X+b ≠ 0) (g.2.2.2.2.trans j.2.2.2.2.symm)
  exact Or.inr (Or.inr (Prod.ext rfl (mul_left_cancel₀ ha.ne' (add_right_cancel eY))))
end OMA.S_mo_240314

namespace OMA.S_mo_240314
open Polynomial
lemma irr {a b c d : ℤ} (ha : a ≠ 0) (e : a*d ≠ b*c)
    (u v w : ℤ) (h : u*a+v*b+w*c=1) : Irreducible (bilinear a b c d) := by
  unfold bilinear
  apply irreducible_C_mul_X_add_C
  · intro z
    have l := congrArg (fun p : ℤ[X] => p.coeff 1) z
    simp only [coeff_add,coeff_C_mul,coeff_X_one,coeff_C,coeff_zero] at l
    norm_num [ha] at l
  intro P hP hQ
  have hd : P ∣ C (a*d-b*c) := by
    rw [show C (a*d-b*c) = C a*(C b*X+C d)-C b*(C a*X+C c) by
      simp only [map_sub,map_mul]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hQ _) (dvd_mul_of_dvd_right hP _)
  have deg := natDegree_le_of_dvd hd (C_ne_zero.mpr (sub_ne_zero.mpr e))
  rw [natDegree_C] at deg
  have z := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg)
  rw [z] at hP hQ ⊢
  let k := P.coeff 0
  have pa : k ∣ a := by simpa only [coeff_add,coeff_C_mul,coeff_X,coeff_C,if_pos,if_false,if_neg,zero_ne_one,one_ne_zero,mul_one,mul_zero,add_zero,zero_add] using (C_dvd_iff_dvd_coeff _ _).mp hP 1
  have pb : k ∣ b := by simpa only [coeff_add,coeff_C_mul,coeff_X,coeff_C,if_pos,if_false,if_neg,zero_ne_one,one_ne_zero,mul_one,mul_zero,add_zero,zero_add] using (C_dvd_iff_dvd_coeff _ _).mp hQ 1
  have pc : k ∣ c := by simpa only [coeff_add,coeff_C_mul,coeff_X,coeff_C,if_pos,if_false,if_neg,zero_ne_one,one_ne_zero,mul_one,mul_zero,add_zero,zero_add] using (C_dvd_iff_dvd_coeff _ _).mp hP 0
  have hk : k ∣ 1 := h ▸ dvd_add (dvd_add (dvd_mul_of_dvd_right pa u)
    (dvd_mul_of_dvd_right pb v)) (dvd_mul_of_dvd_right pc w)
  exact (isUnit_of_dvd_one hk).map C
end OMA.S_mo_240314

open OMA.S_mo_240314

theorem OMA.solution : type_of% @OMA.S_mo_240314.main := by
  refine ⟨?_,?_,?_⟩
  · intro a b c M t s ha hb _ hm ht hs lo ta g
    obtain ⟨p,q,h,w,hp,hq,d⟩ := build (b:=b) (c:=c) ha ht ta
    exact ⟨p,q,h,w,hp,hq,line ha ht hs lo hp hq d,fun _ _ _ _ => pair ha hb,
      fun _ _ _ _ _ _ => triple ha hb hm w⟩
  · rintro a b c M N ha hm hn ⟨x,y,hxy⟩
    intro g
    let d : ℤ := a.gcd c
    have dd : 0<d := by unfold d;exact_mod_cast Int.gcd_pos_of_ne_zero_left c ha.ne'
    have pg : 0<g := by
      change 0 < (d.gcd b:ℤ)
      exact_mod_cast Int.gcd_pos_of_ne_zero_left b dd.ne'
    obtain ⟨A,hA⟩ : g ∣ a := dvd_trans (Int.gcd_dvd_left d b) (Int.gcd_dvd_left a c)
    obtain ⟨B,hB⟩ : g ∣ c := dvd_trans (Int.gcd_dvd_left d b) (Int.gcd_dvd_right a c)
    obtain ⟨C,hC⟩ : g ∣ b := Int.gcd_dvd_right d b
    let D := -(A*x*y+B*x+C*y)
    let u := a.gcdA c*d.gcdA b
    let v := a.gcdB c*d.gcdA b
    let w := d.gcdB b
    have he : u*A+v*B+w*C=1 := by
      have eq : g = u*a + v*c + w*b := bez a b c
      apply mul_left_cancel₀ pg.ne'
      linear_combination -eq - u*hA - v*hB - w*hC
    have pa : 0<A := by nlinarith
    have ev (s t : ℤ) :
        (a*s+b)*(a*t+c)-M = a*g*(A*s*t+B*s+C*t+D) := by
      rw [← hxy]
      unfold D
      rw [hA,hB,hC]
      ring
    have disc : A*D ≠ B*C := by
      have e := ev 0 0
      rw [hA,hB,hC] at e
      intro h
      apply hm.ne'
      linear_combination -e - g^2*h
    refine ⟨A,B,C,D,hA,hB,hC,⟨u,v,w,he⟩,disc,irr pa.ne' disc u v w he,?_,?_⟩
    · intro s t
      rw [← sub_eq_zero,ev,mul_eq_zero,or_iff_right (mul_ne_zero ha.ne' pg.ne')]
    · intro e
      have le := le_of_mul_le_mul_left (e.trans_eq hA) pg
      rw [show (N*N)^3 = (N*N*N)^2 by ring]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le hn.le) hn.le) _
  · intro t N x y ht
    have eq : (t^2*x+t^3)*(t^2*y+t^3)=t^4*N ↔ (x+t)*(y+t)=N := by
      rw [show (t^2*x+t^3)*(t^2*y+t^3)=t^4*((x+t)*(y+t)) by ring,
        mul_right_inj' (by positivity : t^4≠0)]
    unfold sol
    rw [eq]
    omega
