import Q484.Crystal.TraceChangePoint
import Q484.HeightFull.MarkedCurvePoints
import Q484.HeightFull.LongDivisionLabel
namespace Q484.HeightFull
open Q484.Crystal Q484.HeightDisk WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharZero K]
set_option maxHeartbeats 1500000
def shortScale (a : Kˣ) : VariableChange K := ⟨a⁻¹,0,0,0⟩

theorem shortScaleAdd (W : WeierstrassCurve K) [W.IsElliptic] (a : Kˣ)
    (P Q : W.toAffine.Point) :
    traceChangePoint W (shortScale a) (P+Q) =
      traceChangePoint W (shortScale a) P + traceChangePoint W (shortScale a) Q := by
  let f := algebraMap K (AlgebraicClosure K)
  let v := shortScale a
  have change (P : W.toAffine.Point) :
      jetPointMap (v • W) f (traceChangePoint W v P) =
        (show (W.map f).toAffine.Point → (v • W).toAffine.Point → ( (v • W).map f).toAffine.Point from
          fun _ _ => jetPointMap (v • W) f (traceChangePoint W v P)) (jetPointMap W f P) (traceChangePoint W v P) := rfl
  apply jetPointMap_inj (v • W) f
  rw [map_add]
  have hh := trace_change_add (W.map f) (v.map f) (jetPointMap W f P) (jetPointMap W f Q)
  rw [← map_add,← map_variableChange] at hh
  exact hh
end
end Q484.HeightFull
