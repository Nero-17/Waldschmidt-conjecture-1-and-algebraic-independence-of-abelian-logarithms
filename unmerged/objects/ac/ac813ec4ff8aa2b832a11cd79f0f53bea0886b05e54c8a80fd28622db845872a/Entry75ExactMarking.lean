import Q484.CrystalFull.LiftWeierstrass
import Q484.CrystalFull.TransportMarkingMatrix

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull IsLocalRing WeierstrassCurve

set_option maxHeartbeats 2000000

private theorem entry75PointMark {k : Type*} [Field k] [DecidableEq k]
    (D Y : WeierstrassCurve k) [D.IsElliptic] [Y.IsElliptic]
    (v : VariableChange k) (eq : v • D = Y) (f : D.toAffine.Point ≃+ Y.toAffine.Point)
    (hf : ∀ x : D.toAffine.Point, x ≠ 0 →
      affineCoords Y.toAffine (f x) false = traceChangeX v (affineCoords D.toAffine x false) ∧
      affineCoords Y.toAffine (f x) true = traceChangeY v (affineCoords D.toAffine x false)
        (affineCoords D.toAffine x true)) :
    ∀ y, HEq (traceChangePoint D v (f.symm y)) y := by
  subst Y
  intro y
  obtain ⟨x,rfl⟩ := f.surjective y
  rw [f.symm_apply_apply]
  apply heq_of_eq
  cases x with
  | zero => exact (map_zero f).symm
  | some x y h =>
    have hn := Affine.Point.some_ne_zero h
    have g := hf _ hn
    apply affineCoords_inj (v • D).toAffine (Affine.Point.some_ne_zero _)
      ((map_ne_zero_iff f f.injective).mpr hn)
    funext j
    cases j
    · exact g.1.symm
    · exact g.2.symm

theorem entry75ExactMarking {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {B : ValuationSubring K} [DecidableEq (ResidueField B)] {F : IntermediateField ℚ K}
    (D Y : WeierstrassCurve (ResidueField B)) [D.IsElliptic] [Y.IsElliptic]
    (f : D.toAffine.Point ≃+ Y.toAffine.Point) (hi : linear_marking_over B F f.symm)
    (E : WeierstrassCurve K) [E.IsElliptic] :
    let ρ := (residue B).comp (integralPart B.toSubring F).subtype
    let i := B.toSubring.subtype.comp (integralPart B.toSubring F).subtype
    ∃ v : VariableChange (integralPart B.toSubring F), v.map ρ • D = Y ∧
      (∀ x : D.toAffine.Point, x ≠ 0 →
        affineCoords Y.toAffine (f x) false = traceChangeX (v.map ρ) (affineCoords D.toAffine x false) ∧
        affineCoords Y.toAffine (f x) true = traceChangeY (v.map ρ) (affineCoords D.toAffine x false)
          (affineCoords D.toAffine x true)) ∧
      (∀ x : Y.toAffine.Point, x ≠ 0 →
        affineCoords D.toAffine (f.symm x) false = ρ ↑v.u ^ 2 * affineCoords Y.toAffine x false + ρ v.r ∧
        affineCoords D.toAffine (f.symm x) true = ρ ↑v.u ^ 3 * affineCoords Y.toAffine x true +
          ρ ↑v.u ^ 2 * ρ v.s * affineCoords Y.toAffine x false + ρ v.t) ∧
      (∀ y, HEq (traceChangePoint D (v.map ρ) (f.symm y)) y) ∧
      ∀ c d : K, 12*c = E.b₂ → 12*d = (v.map i • E).b₂ →
        traceGauge (-d) * transportVariableMatrix E (v.map i) * traceGauge c =
          !![i v.u,0;0,i (↑v.u⁻¹)] := by
  intro ρ i
  haveI := trace_residue_closed B
  obtain ⟨u,r,s,t,h⟩ := hi.weierstrass
  let v : VariableChange (integralPart B.toSubring F) := ⟨u,r,s,t⟩
  have inv : ρ ↑u⁻¹ * ρ ↑u = 1 := by rw [← map_mul,Units.inv_mul,map_one]
  have hf (x : D.toAffine.Point) (hx : x ≠ 0) :
      affineCoords Y.toAffine (f x) false = traceChangeX (v.map ρ) (affineCoords D.toAffine x false) ∧
      affineCoords Y.toAffine (f x) true = traceChangeY (v.map ρ) (affineCoords D.toAffine x false)
        (affineCoords D.toAffine x true) := by
    obtain ⟨a,b⟩ := h (f x) ((map_ne_zero_iff f f.injective).mpr hx)
    rw [f.symm_apply_apply] at a b
    rw [a,b]
    change _ = ρ ↑u⁻¹ ^ 2 * (ρ ↑u ^ 2 * _ + ρ r - ρ r) ∧
      _ = ρ ↑u⁻¹ ^ 3 * (ρ ↑u ^ 3 * _ + ρ ↑u ^ 2 * ρ s * _ + ρ t -
        ρ s * (ρ ↑u ^ 2 * _ + ρ r - ρ r) - ρ t)
    rw [add_sub_cancel_right, add_sub_right_comm, add_sub_cancel_right,
      mul_left_comm (ρ s), ← mul_assoc (ρ ↑u ^ 2), add_sub_cancel_right]
    rw [← mul_assoc, ← mul_pow, inv, one_pow, one_mul,
      ← mul_assoc, ← mul_pow, inv, one_pow, one_mul]
    exact ⟨rfl,rfl⟩
  have eq := transport_marking_eq D Y f (v.map ρ) (fun x hx => (hf x hx).1) (fun x hx => (hf x hx).2)
  exact ⟨v,eq,hf,h,entry75PointMark D Y _ eq f hf,transport_change_short E (v.map i)⟩

#print axioms entry75ExactMarking
end Q484.JointCrystal
