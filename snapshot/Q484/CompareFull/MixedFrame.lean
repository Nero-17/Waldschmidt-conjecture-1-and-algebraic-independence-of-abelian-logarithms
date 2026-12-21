import Q484.OneEquation.ActualMixedJet
namespace Q484.CompareFull
open Q484.Mixed Filter
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false

open Q484.ChartPhysical Q484.FourierCut
open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField Matrix
open Q484.Main Q484.Division Q484.Geometry
theorem mixedFrameUnit {I V : Type} (J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V]
    (frame : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ)) :
    let ω := (2 : ℂ) * Real.pi * Complex.I
    let U := ω • period (T := J) (periodMatrix frame t)⁻¹ ω⁻¹
    ω ≠ 0 ∧ IsUnit U.det := by
  intro ω U
  have hw : ω ≠ 0 := complexTorusPeriod_ne
  exact ⟨hw, mixed_det_unit (T := J) hw _ _
    (Matrix.mul_nonsing_inv _ (periodMatrix_unit frame t))⟩
#print axioms mixedFrameUnit
end Q484.CompareFull
