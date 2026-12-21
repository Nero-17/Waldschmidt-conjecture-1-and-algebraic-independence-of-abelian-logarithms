import Q484.Crystal.ExceptionNeroFirstCMShiftRealN7
import Q484.Crystal.ExceptionNeroFirstCMShiftBasisN7
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftSame {K : Type} [Field K] [CharZero K]
    (z π : K) (hz : z^2+z+1=0) (hp : π^2=z-1) [(firstCMCurve z).IsElliptic] :
    let P := Classical.choose (firstCMShiftCover z hz)
    let Q := Classical.choose (firstCMShiftReal z hz)
    P.homologyMap () () = Q.homologyMap () () := by
  intro P Q
  let e := (traceTransportBasis (firstCMCurve z)).equiv
  have hn : π ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2≠0)] at hp
    rw [sub_eq_zero.mp hp.symm] at hz
    norm_num at hz
  obtain ⟨b,h0,h1⟩ := firstCMScaleBasisN7 e π hn
  obtain ⟨ph,px,py,_,_⟩ := Classical.choose_spec (firstCMShiftCover z hz)
  obtain ⟨qh,qx,qy,_,_,_,_⟩ := Classical.choose_spec (firstCMShiftReal z hz)
  obtain ⟨pa,pb⟩ := firstCMCurveActual z π hz hp P () () ph px py e (P.homologyMap () ())
    (by intro x; exact e.apply_symm_apply _)
  obtain ⟨qa,qb⟩ := firstCMCurveActual z π hz hp Q () () qh qx qy e (Q.homologyMap () ())
    (by intro x; exact e.apply_symm_apply _)
  apply b.ext
  intro i
  fin_cases i
  · exact (congrArg (P.homologyMap () ()) h0).trans
      ((pa.trans qa.symm).trans (congrArg (Q.homologyMap () ()) h0.symm))
  · exact (congrArg (P.homologyMap () ()) h1).trans
      ((pb.trans qb.symm).trans (congrArg (Q.homologyMap () ()) h1.symm))
#print axioms firstCMShiftSame
end Q484.Crystal.NeroFirstCopy