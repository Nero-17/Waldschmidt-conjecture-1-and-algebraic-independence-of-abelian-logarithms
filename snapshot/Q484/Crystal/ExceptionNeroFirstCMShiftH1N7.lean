import Q484.Crystal.ExceptionNeroFirstCMShiftLocalN7
namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
universe u
variable {R : Type*} [CommRing R] {B C T : Type u}
  [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  {L M J : Type*}

set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
theorem firstPDLocalH1 (P : PDCoordinate R B) (Q : PDCoordinate R C) (S : PDCoordinate R T)
    (F : PrimitiveCover R B C T B C T L M J) (i : L) (j : M)
    (u : (pdChartSquare P Q S).H1 →ₗ[R] (pdChartSquare P Q S).H1)
    (hu : ∀ z : LinearMap.ker (pdChartSquare P Q S).next, ∃ w : LinearMap.ker (pdChartSquare P Q S).next,
      ((P.forms w.val.1.1,Q.forms w.val.1.2),w.val.2) =
        F.oneMap i j ((P.forms z.val.1.1,Q.forms z.val.1.2),z.val.2) ∧
      u (firstPDMk (pdChartSquare P Q S) z) = firstPDMk (pdChartSquare P Q S) w)
    (x : (pdChartSquare P Q S).H1) :
    (curveCechForms R B C T).symm (pdChartEquiv P Q S (u x)) =
      F.homologyMap i j ((curveCechForms R B C T).symm (pdChartEquiv P Q S x)) := by
  let e := LinearEquiv.prodCongr (LinearEquiv.prodCongr P.forms Q.forms) (LinearEquiv.refl R T)
  let a := e.symm.toLinearMap.comp ((F.oneMap i j).comp e.toLinearMap)
  have ha (z) : e (a z) = F.oneMap i j (e z) := e.apply_symm_apply _
  have h := firstPDLocalNatural P Q S F i j u a (by
    intro z
    obtain ⟨w,hw,hw'⟩ := hu z
    exact ⟨w,e.injective (hw.trans (ha z.val).symm),hw'⟩)
    (fun _ => 0) (fun _ => 0) (by
      intro z
      have eq : ((P.forms (a z.val).1.1,Q.forms (a z.val).1.2),(a z.val).2) =
          F.oneMap i j ((P.forms z.val.1.1,Q.forms z.val.1.2),z.val.2) := ha _
      dsimp only
      rw [← eq]
      simp) i j x
  rw [h]
  simp only [PrimitiveCover.homologyMap,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
#print axioms firstPDLocalH1
end Q484.Crystal.NeroFirstCopy