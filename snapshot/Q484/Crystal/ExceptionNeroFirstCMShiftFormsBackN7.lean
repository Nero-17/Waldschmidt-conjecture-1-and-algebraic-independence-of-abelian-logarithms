import Q484.Crystal.ExceptionNeroFirstCMShiftLocalN7

namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false

theorem firstCMFormsBack {R B C T : Type} [CommRing R]
    [CommRing B] [CommRing C] [CommRing T]
    [Algebra R B] [Algebra R C] [Algebra R T]
    [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
    (P : PDCoordinate R B) (Q : PDCoordinate R C) (S : PDCoordinate R T)
    (y : LinearMap.ker (kahlerChartSquare R B C T).next) :
    ∃ w : LinearMap.ker (pdChartSquare P Q S).next,
      ((P.forms w.val.1.1,Q.forms w.val.1.2),w.val.2) = y.val ∧
      pdChartEquiv P Q S (firstPDMk (pdChartSquare P Q S) w) =
        firstPDMk (kahlerChartSquare R B C T) y := by
  let b := LinearEquiv.prodCongr P.forms Q.forms
  let Y := kahlerChartSquare R B C T
  have hw : (b.symm y.val.1,y.val.2) ∈ LinearMap.ker (pdChartSquare P Q S).next := by
    change S.forms.symm (Y.s (b (b.symm y.val.1))) - S.forms.symm (Y.e y.val.2) = 0
    rw [LinearEquiv.apply_symm_apply]
    have hy : Y.s y.val.1 - Y.e y.val.2 = 0 := LinearMap.mem_ker.mp y.property
    exact sub_eq_zero.mpr (congrArg S.forms.symm (sub_eq_zero.mp hy))
  let w : LinearMap.ker (pdChartSquare P Q S).next := ⟨_,hw⟩
  have e : ((P.forms w.val.1.1,Q.forms w.val.1.2),w.val.2) = y.val :=
    Prod.ext (b.apply_symm_apply _) rfl
  refine ⟨w,e,?_⟩
  obtain ⟨v,hv,he⟩ := ChartSquare.compare_mk (pdChartComparison P Q S) w
  have h : v = y := Subtype.ext (hv.trans e)
  subst v
  exact he

#print axioms firstCMFormsBack
end Q484.Crystal.NeroFirstCopy
