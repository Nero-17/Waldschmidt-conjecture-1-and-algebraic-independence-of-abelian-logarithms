import Q484.SingleCrystal.ChainSelectLabelY
import Q484.SingleCrystal.ChainWindowTowerChart
import Q484.JointCrystal.ManyNodeFrameDoubleGrid
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Height.ComplexFactor
open Q484.HeightGrid Q484.Upper
open scoped Classical
variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] [Algebra K ℂ]
local notation "Lab" => Labels (upperMarks (I:=I))
theorem chainSelectMarkedChart {G : Type*} [AddCommGroup G]
    (chart : WindowTowerChart G I) {z : I → ℂ} {Y : ℂ → ℂ}
    (hq : ∀ i (j : upperMarks i), (chart.chart (.inl i)).q (.inl i) j = z j.val)
    (hy : ∀ i : I, (chart.chart (.inl i)).Y = Y)
    {y : I → K} (ey : ∀ i, algebraMap K ℂ (y i) = Y (z i)) :
    ∃ ys : ∀ i, Lab i → K, ∀ i j, algebraMap K ℂ (ys i j) = (chart.chart i).Y ((chart.chart i).q i j) := by
  let ys : ∀ i, Lab i → K
    | .inl _, j => y j.val
    | .inr _, j => Empty.elim j
  refine ⟨ys,?_⟩
  intro i j
  cases i with
  | inr _ => exact Empty.elim j
  | inl i =>
    exact (ey j.val).trans ((congrArg Y (hq i j).symm).trans
      (congrFun (hy i).symm _))
#print axioms chainSelectMarkedChart
end Q484.JointCrystal
