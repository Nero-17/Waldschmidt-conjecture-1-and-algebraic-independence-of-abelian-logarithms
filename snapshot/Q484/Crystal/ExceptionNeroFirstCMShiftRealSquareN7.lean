import Q484.Crystal.ExceptionNeroFirstCMShiftRealN7
import Q484.Crystal.ExceptionNeroFirstCMShiftSquareN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftRealSquare {O R : Type} [CommRing O] [CommRing R] [Algebra O R]
    (z : O) (hz : z^2+z+1=0) [(firstCMCurve z).IsElliptic]
    (u : R) (hu : u^2+u+1=0) [(firstCMCurve u).IsElliptic]
    (eq : algebraMap O R z = u) :
    let Q := Classical.choose (firstCMShiftReal z hz)
    let P := Classical.choose (firstCMShiftReal u hu)
    firstCMShiftIsLift (firstCMCurve z) (firstCMCurve u)
      (Q.left.f ()) (Q.right.f ()) (P.left.f ()) (P.right.f ()) := by
  intro Q P
  obtain ⟨_,qx,qy,qt,qz,_⟩ := Classical.choose_spec (firstCMShiftReal z hz)
  obtain ⟨_,px,py,pt,pz,_⟩ := Classical.choose_spec (firstCMShiftReal u hu)
  have h : (firstCMCurve z).map (algebraMap O R) = firstCMCurve u := by
    rw [WeierstrassCurve.ext_iff]
    simp [firstCMCurve,eq]
  exact firstCMShiftSquare (firstCMCurve z) (firstCMCurve u) h (z^2)
    (Q.left.f ()) (Q.right.f ()) (P.left.f ()) (P.right.f ()) qx qy qt qz
    (by rw [map_pow,eq]; exact px) py (by rw [map_pow,eq]; exact pt) pz
#print axioms firstCMShiftRealSquare
end Q484.Crystal.NeroFirstCopy