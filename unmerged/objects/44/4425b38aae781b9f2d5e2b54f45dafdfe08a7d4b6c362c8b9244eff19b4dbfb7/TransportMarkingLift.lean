import Q484.CrystalFull.TransportMarking
import Q484.CrystalFull.LiftMarkingUnits

namespace Q484.Crystal
open WeierstrassCurve IsLocalRing Q484.CrystalFull
set_option maxHeartbeats 1800000

theorem transport_marking_lift {R k : Type*} [CommRing R] [Field k] [DecidableEq k] [IsAlgClosed k]
    (f : R →+* k) (V W : WeierstrassCurve k) [V.IsElliptic] [W.IsElliptic]
    (e : V.toAffine.Point ≃+ W.toAffine.Point)
    (a b c d t : R) (ha : IsUnit a) (hc : IsUnit c)
    (h : ∀ p : V.toAffine.Point, p ≠ 0 →
      affineCoords W.toAffine (e p) false = f a * affineCoords V.toAffine p false + f b ∧
      affineCoords W.toAffine (e p) true = f c * affineCoords V.toAffine p true +
        f d * affineCoords V.toAffine p false + f t) :
    ∃ v : VariableChange R, v.map f • V = W ∧
      ∀ p : V.toAffine.Point, p ≠ 0 →
        affineCoords W.toAffine (e p) false = traceChangeX (v.map f) (affineCoords V.toAffine p false) ∧
        affineCoords W.toAffine (e p) true = traceChangeY (v.map f) (affineCoords V.toAffine p false)
          (affineCoords V.toAffine p true) := by
  obtain ⟨na,nc,rel⟩ := transport_marking_scale V W e _ _ _ _ _ h
  let v : VariableChange R := ⟨ha.unit * hc.unit⁻¹, -b * ↑ha.unit⁻¹,
    -d * ↑hc.unit⁻¹, (d*b*↑ha.unit⁻¹-t)*↑hc.unit⁻¹⟩
  have ia : f (↑ha.unit⁻¹) = (f a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,show ↑ha.unit⁻¹ * a = 1 by simpa only [ha.unit_spec] using ha.unit.inv_mul,map_one]
  have ic : f (↑hc.unit⁻¹) = (f c)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,show ↑hc.unit⁻¹ * c = 1 by simpa only [hc.unit_spec] using hc.unit.inv_mul,map_one]
  have hu : (↑((v.map f).u⁻¹) : k) = f c/f a := by
    change f (↑((ha.unit * hc.unit⁻¹)⁻¹)) = _
    rw [mul_inv_rev,inv_inv,Units.val_mul,map_mul,ia,hc.unit_spec,div_eq_mul_inv]
  have sq : (f c/f a)^2 = f a := by rw [div_pow,rel]; field_simp
  have cb : (f c/f a)^3 = f c := by rw [pow_succ,sq]; field_simp
  have hx (x : k) : traceChangeX (v.map f) x = f a*x+f b := by
    rw [traceChangeX,hu,sq]
    change f a * (x - f (-b * ↑ha.unit⁻¹)) = _
    rw [map_mul,map_neg,ia]
    field_simp
    <;> ring
  have hy (x y : k) : traceChangeY (v.map f) x y = f c*y+f d*x+f t := by
    rw [traceChangeY,hu,cb]
    change f c*(y-f (-d * ↑hc.unit⁻¹)*(x-f (-b * ↑ha.unit⁻¹)) -
      f ((d*b*↑ha.unit⁻¹-t)*↑hc.unit⁻¹)) = _
    simp only [map_mul,map_neg,map_sub,ia,ic]
    field_simp
    <;> ring
  refine ⟨v,transport_marking_eq V W e (v.map f) ?_ ?_,?_⟩
  · intro p hp
    rw [hx,(h p hp).1]
  · intro p hp
    rw [hy,(h p hp).2]
  · intro p hp
    rw [hx,hy]
    exact h p hp

theorem transport_marking_integral {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {B : ValuationSubring K} [DecidableEq (ResidueField B)] {F : IntermediateField ℚ K}
    (V W : WeierstrassCurve (ResidueField B)) [V.IsElliptic] [W.IsElliptic]
    (e : V.toAffine.Point ≃+ W.toAffine.Point) (he : linear_marking_over B F e) :
    let f := (residue B).comp (integralPart B.toSubring F).subtype
    ∃ v : VariableChange (integralPart B.toSubring F), v.map f • V = W ∧
      ∀ p : V.toAffine.Point, p ≠ 0 →
        affineCoords W.toAffine (e p) false = traceChangeX (v.map f) (affineCoords V.toAffine p false) ∧
        affineCoords W.toAffine (e p) true = traceChangeY (v.map f) (affineCoords V.toAffine p false)
          (affineCoords V.toAffine p true) := by
  intro f
  haveI := trace_residue_closed B
  obtain ⟨a,b,c,d,t,ha,hc,h⟩ := he.units
  exact transport_marking_lift f V W e a b c d t ha hc h

end Q484.Crystal

