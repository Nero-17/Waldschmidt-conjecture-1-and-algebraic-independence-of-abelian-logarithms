import Q484.Crystal.ExceptionNeroFirstCMShiftLevelDownN7
import Q484.Crystal.ExceptionNeroFirstCMShiftRealSquareN7
import Q484.Crystal.ExceptionNeroFirstCMShiftLevelN7

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftLevelSquareN7 {L : Type} [Field L] (BV : ValuationSubring L)
    (ζ : BV) (hz : ζ^2+ζ+1=0) (unit : IsUnit (16 : BV)) {m n : ℕ} (h : m ≤ n) :
    let z := algebraMap BV (firstCMLevelRing BV n) ζ
    let u := algebraMap BV (firstCMLevelRing BV m) ζ
    letI : Algebra (firstCMLevelRing BV n) (firstCMLevelRing BV m) :=
      (firstCMLevelDownN7 BV h).toAlgebra
    ∃ (hn : z^2+z+1=0) (hm : u^2+u+1=0)
      (en : (firstCMCurve z).IsElliptic) (em : (firstCMCurve u).IsElliptic),
    letI := en
    letI := em
    let Q := Classical.choose (firstCMShiftReal z hn)
    let P := Classical.choose (firstCMShiftReal u hm)
    firstCMShiftIsLift (firstCMCurve z) (firstCMCurve u)
      (Q.left.f ()) (Q.right.f ()) (P.left.f ()) (P.right.f ()) := by
  intro z u
  letI : Algebra (firstCMLevelRing BV n) (firstCMLevelRing BV m) :=
    (firstCMLevelDownN7 BV h).toAlgebra
  have hn : z^2+z+1=0 := by
    simpa only [z,map_pow,map_add,map_one,map_zero] using
      congrArg (algebraMap BV (firstCMLevelRing BV n)) hz
  have hm : u^2+u+1=0 := by
    simpa only [u,map_pow,map_add,map_one,map_zero] using
      congrArg (algebraMap BV (firstCMLevelRing BV m)) hz
  letI en : (firstCMCurve z).IsElliptic := by
    constructor
    rw [firstCMCurveDeltaN7 z hn]
    simpa only [map_ofNat] using unit.map (algebraMap BV (firstCMLevelRing BV n))
  letI em : (firstCMCurve u).IsElliptic := by
    constructor
    rw [firstCMCurveDeltaN7 u hm]
    simpa only [map_ofNat] using unit.map (algebraMap BV (firstCMLevelRing BV m))
  exact ⟨hn,hm,en,em,firstCMShiftRealSquare z hn u hm (firstCMLevelDownN7_map BV h ζ)⟩

#print axioms firstCMShiftLevelSquareN7
end Q484.Crystal.NeroFirstCopy