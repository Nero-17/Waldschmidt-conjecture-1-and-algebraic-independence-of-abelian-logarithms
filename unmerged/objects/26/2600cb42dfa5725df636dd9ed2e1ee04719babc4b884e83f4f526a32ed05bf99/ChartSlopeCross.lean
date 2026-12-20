import Q484.HeightFull.ChartSlope

namespace Q484.HeightGrid
open Q484.Height Filter Topology
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem sigma_chord_cross (S X Y ζ : K → K) (B : AddSubgroup K) (hb : (B : Set K) ∈ 𝓝 0)
    (u v : K) (hu : u ∈ B) (hv : v ∈ B) (su : S u ≠ 0) (sv : S v ≠ 0)
    (diff : ∀ x ∈ B, S x ≠ 0 → ∀ y ∈ B, S y ≠ 0 →
      S (x+y)*S (x-y) = (X y-X x)*(S x^2*S y^2))
    (du : HasDerivAt S (ζ u*S u) u) (dv : HasDerivAt S (ζ v*S v) v)
    (ds : HasDerivAt S (ζ (u+v)*S (u+v)) (u+v))
    (xu : HasDerivAt X (Y u) u) (xv : HasDerivAt X (Y v) v) :
    (ζ (u+v)-ζ u-ζ v)*(2*(X u-X v)) = Y u-Y v := by
  have shift (f : K → K) (a b : K) (h : HasDerivAt f b a) :
      HasDerivAt (fun t => f (a+t)) b 0 := by
    have h' : HasDerivAt f b (a+0) := by simpa using h
    simpa [Function.comp_def] using h'.comp (0:K) ((hasDerivAt_id' (0:K)).const_add a)
  have dh : HasDerivAt S (ζ (u+v)*S (u+v)) (u+v+(0+0)) := by simpa using ds
  have lhs := (dh.comp (0:K) (((hasDerivAt_id' (0:K)).add
    (hasDerivAt_id' (0:K))).const_add (u+v))).mul_const (S (u-v))
  have rhs := ((shift X v _ xv).sub (shift X u _ xu)).mul
    (((shift S u _ du).pow 2).mul ((shift S v _ dv).pow 2))
  have H := lhs.unique (rhs.congr_of_eventuallyEq (by
    filter_upwards [hb,(shift S u _ du).continuousAt.eventually_ne (by simpa using su),
      (shift S v _ dv).continuousAt.eventually_ne (by simpa using sv)] with t ht h1 h2
    have e := diff _ (B.add_mem hu ht) h1 _ (B.add_mem hv ht) h2
    rw [show u+t+(v+t)=u+v+(t+t) by ring,show u+t-(v+t)=u-v by ring] at e
    exact e))
  simp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,add_zero,Nat.cast_ofNat,Nat.reduceSub,pow_one] at H
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 su) (pow_ne_zero 2 sv))
  linear_combination -H + (2 * ζ (u+v)) * diff u hu su v hv sv

theorem sigma_tangent_cross (X Y ζ : K → K) (u d : K)
    (dx : HasDerivAt X (Y u) u) (dy : HasDerivAt Y d u)
    (dz : DifferentiableAt K ζ u) (dz' : DifferentiableAt K ζ (u+u))
    (cross : ∀ᶠ v in 𝓝 u, (ζ (u+v)-ζ u-ζ v)*(2*(X u-X v)) = Y u-Y v) :
    (ζ (u+u)-ζ u-ζ u)*(2*Y u) = d := by
  have lhs := (((dz'.hasDerivAt.comp u ((hasDerivAt_id' u).const_add u)).sub_const
    (ζ u)).sub dz.hasDerivAt).mul ((dx.const_sub (X u)).const_mul 2)
  have H := lhs.unique ((dy.const_sub (Y u)).congr_of_eventuallyEq cross)
  simp only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,sub_self,mul_zero,zero_add] at H
  linear_combination -H

end
end Q484.HeightGrid

