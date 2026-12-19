import Q484.HeightComplex.MarkedChartAdd
import Q484.HeightComplex.PoleMarks
import Q484.HeightComplex.PrincipalChart
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1700000
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}

namespace MarkedArchClassical
variable (data : MarkedArchClassical E e s c g₂)

theorem chartNeg (z : ℂ) (hz : data.S z ≠ 0) : data.S (-z) ≠ 0 := by
  rw [data.disc.odd z trivial]
  exact neg_ne_zero.mpr hz

theorem chartEvenX (z : ℂ) (hz : data.S z ≠ 0) : data.X (-z) = data.X z := by
  have h := data.disc.diff z trivial (-z) trivial
  rw [add_neg_cancel,data.disc.zero,zero_mul,data.disc.coord _ trivial (data.chartNeg z hz),
    data.disc.coord _ trivial hz,data.disc.odd z trivial] at h
  apply mul_right_cancel₀ (pow_ne_zero 4 hz)
  linear_combination -h

theorem chartOddY (z : ℂ) (hz : data.S z ≠ 0) : data.Y (-z) = -data.Y z := by
  have left := (data.disc.dx _ trivial (data.chartNeg z hz)).comp z (hasDerivAt_id' z).neg
  have he : (fun x => data.X (-x)) =ᶠ[𝓝 z] data.X := by
    filter_upwards [(data.h.diff z).continuousAt.eventually_ne hz] with x hx
    exact data.chartEvenX x hx
  have h := left.unique ((data.disc.dx z trivial hz).congr_of_eventuallyEq he)
  linear_combination -h

theorem chartOddZeta (z : ℂ) (hz : data.S z ≠ 0) : data.ζ (-z) = -data.ζ z := by
  have left := (data.disc.ds _ trivial (data.chartNeg z hz)).comp z (hasDerivAt_id' z).neg
  change HasDerivAt (fun x => data.S (-x)) _ z at left
  rw [show (fun x => data.S (-x)) = -data.S from funext fun x => data.disc.odd x trivial] at left
  have h := left.unique (data.disc.ds z trivial hz).neg
  rw [data.disc.odd z trivial] at h
  apply mul_right_cancel₀ hz
  linear_combination h

theorem chartSubNe (z u : ℂ) (hz : data.S z ≠ 0) (hu : data.S u ≠ 0)
    (hx : data.X z - data.X u ≠ 0) : data.S (z-u) ≠ 0 := by
  intro h
  have eq := data.disc.diff z trivial u trivial
  rw [h,mul_zero,data.disc.coord _ trivial hu,data.disc.coord _ trivial hz] at eq
  apply mul_ne_zero (mul_ne_zero hx (pow_ne_zero 2 hz)) (pow_ne_zero 2 hu)
  linear_combination eq

theorem chartSimple {a : ℂ}
    (hζ : ∀ z, data.S z ≠ 0 → data.ζ z = FW.zeta data.periods z + a*z)
    (z u : ℂ) (hz : data.S z ≠ 0) (hu : data.S u ≠ 0) (hx : data.X z - data.X u ≠ 0) :
    FW.zeta data.periods (z-u) - FW.zeta data.periods z + FW.zeta data.periods u =
      (data.Y z + data.Y u) / (2*(data.X z - data.X u)) := by
  have hs := data.chartSubNe z u hz hu hx
  have h := data.chartAdd z (-u) (data.chartNeg u hu) hz hs
    (by rw [data.chartEvenX u hu]; exact hx)
  rw [← sub_eq_add_neg,data.chartEvenX u hu,data.chartOddY u hu,sub_neg_eq_add,
    data.chartOddZeta u hu,hζ _ hs,hζ _ hz,hζ _ hu] at h
  linear_combination h

#print axioms chartSimple
end MarkedArchClassical
end Q484.HeightFull
