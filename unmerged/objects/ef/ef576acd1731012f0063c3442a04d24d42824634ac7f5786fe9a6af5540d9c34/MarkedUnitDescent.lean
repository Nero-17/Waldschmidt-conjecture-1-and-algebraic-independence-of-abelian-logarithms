import Q484.HeightFull.MarkedUnitAnalytic

namespace Q484.Height.MarkedUnit
open Q484.HeightGrid

variable {F : Type} [Field F] (σ : F →+* ℂ)
    {S A X Y ζ : ℂ → ℂ} (d : SlopeDisc S A X Y ζ ⊤)
    (q u v : ℂ) (su : S u ≠ 0) (sv : S v ≠ 0) (sq : S q ≠ 0)
    (suv : S (u+v) ≠ 0) (svq : S (v+q) ≠ 0) (suq : S (u+q) ≠ 0)
    (suvq : S (u+v+q) ≠ 0) (c : F) (hc : σ c = sigmaMultiply S u v q)

include d su sv sq suv svq suq suvq hc in
theorem sigmaProduct_descent
    (sumq : S (-u+q) ≠ 0) (svmq : S (-v+q) ≠ 0) (swmq : S (-(u+v)+q) ≠ 0)
    (b x y z w : F) (hb : σ b = sigmaMultiply S (-u) (-v) q)
    (hx : σ x = X q) (hy : σ y = X u) (hz : σ z = X v) (hw : σ w = X (u+v)) :
    c*b = (x-w)/((x-y)*(x-z)) := by
  have h := cocycle_reflection (sigmaH S q) X q u v 1 one_ne_zero
    (sigmaH_reflect d q u su sq suq sumq) (sigmaH_reflect d q v sv sq svq svmq)
    (sigmaH_reflect d q (u+v) suv sq suvq swmq)
  rw [sigmaC,sigmaC,one_pow,one_mul] at h
  apply σ.injective
  rw [map_mul,hc,hb,map_div₀,map_mul,map_sub,map_sub,map_sub,hx,hy,hz,hw]
  exact h

include d su sv sq suv svq suq suvq hc in
theorem sigmaFour_descent (t : ℂ) (a b e f : F)
    (ha : σ a = ζ (t+(q-t)) - ζ t - ζ (q-t))
    (hb : σ b = ζ (u+t) - ζ u - ζ t)
    (he : σ e = ζ (v+(q-t)) - ζ v - ζ (q-t))
    (hf : σ f = ζ ((u+t)+(v+q-t)) - ζ (u+t) - ζ (v+q-t)) :
    c⁻¹ = a-b-e-f := by
  have h := sigmaH_inverse d q u v su sv sq suv svq suq suvq
  rw [sigmaC,one_mul,fourSlope ζ (fun i j => ζ (i+j) - ζ i - ζ j) u v q t
    (fun _ _ => rfl)] at h
  apply σ.injective
  rw [map_inv₀,hc,map_sub,map_sub,map_sub,ha,hb,he,hf]
  exact h

#print axioms sigmaProduct_descent
#print axioms sigmaFour_descent
end Q484.Height.MarkedUnit
