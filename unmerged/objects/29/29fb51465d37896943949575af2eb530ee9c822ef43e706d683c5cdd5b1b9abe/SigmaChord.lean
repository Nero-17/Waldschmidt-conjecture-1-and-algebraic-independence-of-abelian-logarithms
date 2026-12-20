import Q484.HeightFull.ChartSlopeDisc
import Q484.HeightFull.SigmaCocycle
open scoped NumberField
namespace Q484.Height

open Q484.HeightGrid Filter Topology
variable {S A X Y ζ : ℂ → ℂ}
set_option maxHeartbeats 2000000

theorem sigmaChord_tangent (d : SlopeDisc S A X Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (u v : ℂ) (su : S u ≠ 0) (sv : S v ≠ 0) (suv : S (u+v) ≠ 0)
    (eq : X u = X v) :
    Y v ≠ 0 ∧ (ζ (u+v)-ζ u-ζ v)*(2*Y v) = deriv Y v := by
  have dif (y : ℂ) (sy : S y ≠ 0) :
      S (u+y)*S (u-y) = (X y-X u)*(S u^2*S y^2) := by
    rw [d.diff u trivial y trivial,d.coord u trivial su,d.coord y trivial sy]
    ring
  have sd : S (u-v) = 0 := by
    have e := dif v sv
    rw [eq,sub_self,zero_mul] at e
    exact (mul_eq_zero.mp e).resolve_left suv
  have ds := d.ds v trivial sv
  have duv := d.ds (u+v) trivial suv
  have dx := d.dx v trivial sv
  have near := ds.continuousAt.eventually_ne sv
  constructor
  · have dm : DifferentiableAt ℂ S (u-v) := by
      by_contra h
      exact simple _ sd (deriv_zero_of_not_differentiableAt h)
    have lhs := (duv.comp v ((hasDerivAt_id' v).const_add u)).mul
      (dm.hasDerivAt.comp v ((hasDerivAt_id' v).const_sub u))
    have rhs := (dx.sub_const (X u)).mul ((ds.pow 2).const_mul (S u^2))
    have he := lhs.unique (rhs.congr_of_eventuallyEq (by
      filter_upwards [near] with y sy
      exact dif y sy))
    intro hy
    simp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,sd,eq,hy,
      sub_self,mul_zero,zero_mul,zero_add,add_zero,mul_one,mul_neg,neg_eq_zero] at he
    exact (mul_ne_zero suv (simple _ sd)) he
  · have lhs := ((((d.dz _ trivial suv).hasDerivAt.comp v
      ((hasDerivAt_id' v).const_add u)).sub_const (ζ u)).sub
        (d.dz v trivial sv).hasDerivAt).mul ((dx.const_sub (X u)).const_mul 2)
    have he := lhs.unique (((d.dy v trivial sv).hasDerivAt.const_sub (Y u)).congr_of_eventuallyEq (by
      filter_upwards [near,(duv.continuousAt.comp
        (continuousAt_const.add continuousAt_id)).eventually_ne suv] with y sy suy
      exact d.cross trivial trivial su sy suy))
    simp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,eq,sub_self,
      mul_zero,zero_add] at he
    linear_combination -he

theorem sigmaChord_algebraic (L : Type) [Field L] [Algebra L ℂ]
    (d : SlopeDisc S A X Y ζ ⊤) (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (u v : ℂ) (su : S u ≠ 0) (sv : S v ≠ 0) (suv : S (u+v) ≠ 0)
    (cu : ∃ x y dy : L, algebraMap L ℂ x = X u ∧ algebraMap L ℂ y = Y u ∧
      algebraMap L ℂ dy = deriv Y u)
    (cv : ∃ x y dy : L, algebraMap L ℂ x = X v ∧ algebraMap L ℂ y = Y v ∧
      algebraMap L ℂ dy = deriv Y v) :
    ∃ r : L, algebraMap L ℂ r = ζ (u+v)-ζ u-ζ v := by
  obtain ⟨x,y,_,hx,hy,_⟩ := cu
  obtain ⟨a,b,c,ha,hb,hc⟩ := cv
  by_cases h : X u = X v
  · obtain ⟨hn,he⟩ := sigmaChord_tangent d simple u v su sv suv h
    refine ⟨c/(2*b), ?_⟩
    rw [map_div₀,map_mul,map_ofNat,hc,hb]
    exact ((eq_div_iff (mul_ne_zero two_ne_zero hn)).mpr he).symm
  · refine ⟨(y-b)/(2*(x-a)), ?_⟩
    rw [map_div₀,map_mul,map_ofNat,map_sub,map_sub,hx,hy,ha,hb]
    exact ((eq_div_iff (mul_ne_zero two_ne_zero (sub_ne_zero.mpr h))).mpr
      (d.cross trivial trivial su sv suv)).symm

theorem sigmaMultiply_inverse (d : SlopeDisc S A X Y ζ ⊤)
    (z v w : ℂ) (sz : S z ≠ 0) (sv : S v ≠ 0) (sw : S w ≠ 0)
    (szv : S (z+v) ≠ 0) (svw : S (v+w) ≠ 0) (szw : S (z+w) ≠ 0)
    (szvw : S (z+v+w) ≠ 0) :
    (sigmaMultiply S z v w)⁻¹ =
      -(ζ (z+v)-ζ z-ζ v) - (ζ (z+v+w)-ζ (z+v)-ζ w) := by
  have h := sigma_three S A ζ ⊤ d.nh d.diff d.odd d.zero d.one z v w trivial trivial trivial
    (d.ds _ trivial sz) (d.ds _ trivial sv) (d.ds _ trivial sw) (d.ds _ trivial szv)
    (d.ds _ trivial szvw)
  unfold sigmaMultiply sigmaInverse
  simp only [sigmaLead, if_neg sz, if_neg sv, if_neg sw, if_neg szv, if_neg svw,
    if_neg szw, if_neg szvw]
  field_simp
  all_goals first | linear_combination h | linear_combination -h

theorem sigmaMultiply_algebraic (L : Type) [Field L] [Algebra L ℂ]
    (d : SlopeDisc S A X Y ζ ⊤) (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (z v w : ℂ) (sz : S z ≠ 0) (sv : S v ≠ 0) (sw : S w ≠ 0)
    (szv : S (z+v) ≠ 0) (svw : S (v+w) ≠ 0) (szw : S (z+w) ≠ 0)
    (szvw : S (z+v+w) ≠ 0)
    (coord : ∀ t, t ∈ ({z,v,w,z+v} : Set ℂ) → ∃ x y dy : L,
      algebraMap L ℂ x = X t ∧ algebraMap L ℂ y = Y t ∧ algebraMap L ℂ dy = deriv Y t) :
    ∃ x : L, algebraMap L ℂ x = sigmaMultiply S z v w := by
  obtain ⟨r,hr⟩ := sigmaChord_algebraic L d simple z v sz sv szv
    (coord z (by simp)) (coord v (by simp))
  obtain ⟨s,hs⟩ := sigmaChord_algebraic L d simple (z+v) w szv sw szvw
    (coord (z+v) (by simp)) (coord w (by simp))
  exact ⟨(-r-s)⁻¹, by rw [map_inv₀,map_sub,map_neg,hr,hs,
    ← sigmaMultiply_inverse d z v w sz sv sw szv svw szw szvw, inv_inv]⟩

end Q484.Height
