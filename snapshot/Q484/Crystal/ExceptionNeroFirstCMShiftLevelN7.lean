import Q484.Crystal.ExceptionNeroFirstCMShiftSquareN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftLevel {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (z : O) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic]
    (u : R) (hu : u^2+u+1=0) [(firstCMCurve u).IsElliptic]
    (eq : algebraMap O R z = u) :
    let Q := Classical.choose (firstCMShiftCover z hz)
    let P := Classical.choose (firstCMShiftCover u hu)
    firstCMShiftIsLift (firstCMCurve z) (firstCMCurve u)
      (Q.left.f ()) (Q.right.f ()) (P.left.f ()) (P.right.f ()) := by
  intro Q P
  obtain ⟨_,qx,qy,qt,qz⟩ := Classical.choose_spec (firstCMShiftCover z hz)
  obtain ⟨_,px,py,pt,pz⟩ := Classical.choose_spec (firstCMShiftCover u hu)
  have h : (firstCMCurve z).map (algebraMap O R) = firstCMCurve u := by
    rw [WeierstrassCurve.ext_iff]
    simp [firstCMCurve,eq]
  exact firstCMShiftSquare (firstCMCurve z) (firstCMCurve u) h (z^2)
    (Q.left.f ()) (Q.right.f ()) (P.left.f ()) (P.right.f ()) qx qy qt qz
    (by rw [map_pow,eq]; exact px) py (by rw [map_pow,eq]; exact pt) pz
theorem firstCMShiftAllLevels {O : Type} [CommRing O]
    (z : O) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic] (unit : IsUnit (16:O)) :
    let Q := Classical.choose (firstCMShiftCover z hz)
    ∀ (R : Type) [CommRing R] [Algebra O R],
      let u := algebraMap O R z
      ∃ (hu : u^2+u+1=0) (ell : (firstCMCurve u).IsElliptic),
      letI := ell
      let P := Classical.choose (firstCMShiftCover u hu)
      firstCMShiftIsLift (firstCMCurve z) (firstCMCurve u)
        (Q.left.f ()) (Q.right.f ()) (P.left.f ()) (P.right.f ()) := by
  intro Q R _ _ u
  have hu : u^2+u+1=0 := by
    simpa only [map_pow,map_add,map_one,map_zero] using congrArg (algebraMap O R) hz
  letI ell : (firstCMCurve u).IsElliptic := by
    constructor
    rw [firstCMCurveDeltaN7 u hu]
    simpa only [map_ofNat] using unit.map (algebraMap O R)
  exact ⟨hu,ell,firstCMShiftLevel z hz u hu rfl⟩
#print axioms firstCMShiftAllLevels
end Q484.Crystal.NeroFirstCopy