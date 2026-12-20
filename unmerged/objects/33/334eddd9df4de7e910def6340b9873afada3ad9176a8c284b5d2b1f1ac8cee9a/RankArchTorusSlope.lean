import Q484.HeightComplex.PoleTorGauss
namespace Q484.Height
open Q484.HeightFull Q484.HeightFull.MarkedArchSigmaData
attribute [local instance] MarkedArchSigmaData.group
variable {A F K : Type} [AddCommGroup A] [Field F] [Field K]
    {τ : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {lg : A → ℂ}
    (d : MarkedArchSigmaData τ g₂ x y S lg)
set_option maxHeartbeats 1600000
include d in
theorem rankArchTorusSlopeAssoc (R a c : A) (hr : R ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hra : R+a ≠ 0) (hac : a+c ≠ 0) (ht : R+a+c ≠ 0) :
    algebraicSlope g₂ x y R a + algebraicSlope g₂ x y (R+a) c =
      algebraicSlope g₂ x y a c + algebraicSlope g₂ x y R (a+c) := by
  have e (u v : A) : d.proj (lg u + lg v) = d.emb (u+v) := by rw [map_add,d.law,d.law,map_add]
  have h (u v : A) (r s : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (huv : u+v ≠ 0)
      (er : d.proj r = d.emb u) (es : d.proj s = d.emb v) :
      τ (algebraicSlope g₂ x y u v) = d.ζ (r+s) - d.ζ r - d.ζ s := by
    rw [← d.slopeValue u v r s er es hu hv]
    exact coverSlope_eq d.disc d.periods.simple r s (d.nz _ _ er hu) (d.nz _ _ es hv)
      (d.nz (u+v) _ (by rw [map_add,er,es,map_add]) huv)
  apply τ.injective
  rw [map_add,map_add,h R a _ _ hr ha hra (d.law R) (d.law a),
    h (R+a) c _ _ hra hc ht (e R a) (d.law c),h a c _ _ ha hc hac (d.law a) (d.law c),
    h R (a+c) _ _ hr hac (by rwa [← add_assoc]) (d.law R) (e a c),add_assoc (lg R)]
  ring

include d in
theorem rankArchTorusSlope (σ : F →+* K) (R a c : A) (hr : R ≠ 0) (ha : a ≠ 0) (hc : c ≠ 0)
    (hra : R+a ≠ 0) (hac : a+c ≠ 0) (ht : R+a+c ≠ 0)
    (ζz ζq ζs BR Bs : K)
    (hz : ζs = ζz + ζq + σ (algebraicSlope g₂ x y a c))
    (hb : Bs = BR - ζs - σ (algebraicSlope g₂ x y R (a+c))) :
    σ (algebraicSlope g₂ x y R a + algebraicSlope g₂ x y (R+a) c) =
      -(ζz + ζq + Bs - BR) := by
  rw [rankArchTorusSlopeAssoc d R a c hr ha hc hra hac ht,map_add,hb,hz]
  ring
#print axioms rankArchTorusSlopeAssoc
#print axioms rankArchTorusSlope
end Q484.Height
