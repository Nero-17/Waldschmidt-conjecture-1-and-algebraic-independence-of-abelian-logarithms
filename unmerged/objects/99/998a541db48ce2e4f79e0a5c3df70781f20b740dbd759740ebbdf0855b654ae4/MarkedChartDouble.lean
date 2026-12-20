import Q484.HeightComplex.MarkedChartDeriv
import Q484.HeightComplex.MarkedArchAddition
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

variable (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
include hζ

theorem chartCrossDeriv (z v : ℂ) (hz : data.S z ≠ 0) (hv : data.S v ≠ 0)
    (hs : data.S (z+v) ≠ 0) :
    (-data.X (z+v) + data.X z) * (2*(data.X z - data.X v)) +
      (data.ζ (z+v)-data.ζ z-data.ζ v) * (2*data.Y z) =
      6 * data.X z ^ 2 - algebraMap L ℂ g₂ / 2 := by
  have h := (hζ (z+v) hs).comp z ((hasDerivAt_id' z).add_const v)
  change HasDerivAt (fun x => data.ζ (x+v)) _ z at h
  have lhs := ((h.sub (hζ z hz)).sub_const (data.ζ v)).mul
    (((data.chartX z hz).sub_const (data.X v)).const_mul (2 : ℂ))
  have he : (fun x => (data.ζ (x+v)-data.ζ x-data.ζ v)*(2*(data.X x-data.X v))) =ᶠ[𝓝 z]
      (fun x => data.Y x - data.Y v) := by
    filter_upwards [(data.h.diff z).continuousAt.eventually_ne hz,
      ((data.h.diff (z+v)).continuousAt.comp (f := fun x : ℂ => x + v) (((hasDerivAt_id' z).add_const v).continuousAt)).eventually_ne hs]
      with x hx hxx
    exact data.disc.cross trivial trivial hx hv hxx
  have eq := lhs.unique (((data.chartY z hz).sub_const (data.Y v)).congr_of_eventuallyEq he)
  simpa only [Pi.sub_apply,mul_one,sub_neg_eq_add] using eq

theorem chartDouble (z u : ℂ) (hz : data.S z ≠ 0) (hu : data.S u ≠ 0)
    (hs : data.S (z-u) ≠ 0) (hx : data.X z - data.X u ≠ 0) :
    data.X (z-u) = ((data.Y z + data.Y u)/(2*(data.X z-data.X u)))^2 -
      data.X z - data.X u := by
  have hv := data.chartNeg u hu
  have a := data.chartCrossDeriv hζ z (-u) hz hv hs
  have b := data.chartCrossDeriv hζ (-u) z hv hz (by rw [add_comm]; exact hs)
  have d := data.disc.cross (u := z) (v := -u) trivial trivial hz hv hs
  rw [add_comm (-u) z] at b
  simp only [← sub_eq_add_neg,data.chartEvenX u hu,data.chartOddY u hu,sub_neg_eq_add] at a b d
  rw [← (eq_div_iff (mul_ne_zero two_ne_zero hx)).mpr d]
  apply mul_right_cancel₀ hx
  linear_combination (-1/4 : ℂ) * a + (1/4 : ℂ) * b -
    ((data.ζ (z-u)-data.ζ z-data.ζ (-u))/2) * d

#print axioms chartDouble
end MarkedArchClassical
end Q484.HeightFull




