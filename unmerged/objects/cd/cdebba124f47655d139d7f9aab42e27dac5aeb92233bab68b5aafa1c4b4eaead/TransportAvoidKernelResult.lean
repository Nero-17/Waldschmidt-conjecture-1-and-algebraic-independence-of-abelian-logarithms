import Q484.CrystalFull.TransportAvoidKernelValue
import Q484.CrystalFull.TransportAvoidKernelChord
import Q484.Crystal.ChordEncoding
import Q484.Crystal.TraceSlopeCoordinate
namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial Filter WeierstrassCurve.Affine
variable {O k K : Type*} [CommRing O] [Field k] [Field K]
    [DecidableEq K] [Infinite K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    {D : WeierstrassCurve k} [D.IsElliptic]
    [Algebra O E.toAffine.FunctionField]
    {R : Subalgebra O E.toAffine.FunctionField} {v : R →+* k}
    (ι : O →+* K) (ρ : O →+* k)
    (hc : ∀ c : O, TransportAt v (algebraMap K E.toAffine.FunctionField (ι c)) (ρ c))
    (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A a p)
set_option maxHeartbeats 1400000

variable [DecidableEq k]
include hc hp in
theorem transport_vertical_result (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map ι ∘ T) a)
    (Q : E.toAffine.Point) (P U V Z : D.toAffine.Point)
    (hq : -a Q ≠ 0) (hv : V ≠ 0) (hz : U+V = Z)
    (hg : onGraph D.toAffine (fun j => MvPolynomial.map ρ (T (false,j)))
      (fun j => MvPolynomial.map ρ (T (true,j))) P U)
    (h : ∀ b, TransportAt v (A.τ Q (traceFormulaCoords E.toAffine b))
      (affineCoords D.toAffine P b))
    (hw : ∀ b, TransportAt v (algebraMap K E.toAffine.FunctionField
      (affineCoords E.toAffine (-a Q) b)) (affineCoords D.toAffine V b))
    (h₁ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₁) D.a₁)
    (h₂ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₂) D.a₂)
    (h₃ : TransportAt v (algebraMap K E.toAffine.FunctionField E.a₃) D.a₃)
    (hne : Z ≠ 0 → affineCoords D.toAffine U false ≠ affineCoords D.toAffine V false)
    (hy : Z = 0 → affineCoords D.toAffine U true ≠ affineCoords D.toAffine V true)
    (c : O) :
    (Z ≠ 0 → ∀ b, TransportAt v (p (traceFormulaCoords E.toAffine b))
      (affineCoords D.toAffine Z b)) ∧
    (Z = 0 → TransportAt v (p (traceGenericX E.toAffine) /
      (p (traceGenericY E.toAffine) - algebraMap K E.toAffine.FunctionField (ι c))) 0 ∧
      TransportAt v (p (traceGenericY E.toAffine) -
        algebraMap K E.toAffine.FunctionField (ι c))⁻¹ 0) := by
  letI := finite_kernel_of_graph g
  have H := transport_vertical_value ι ρ hc A a p hp T g Q P U hg h
  have e := transport_vertical_output_chord A a p hp Q hq
  constructor
  · intro nz b
    have eq := (affine_chord_iff D.toAffine U V Z hg.2.2.1 hv nz (hne nz)).mp hz
    have res := TransportAt.chord (W := E.map (algebraMap K E.toAffine.FunctionField))
      (E := D) h₁ h₂ h₃ (H false) (H true) (hw false) (hw true) e eq (hne nz)
    cases b
    · exact res.1
    · exact res.2
  · intro z
    have eq : affineCoords D.toAffine U false = affineCoords D.toAffine V false := by
      have neg : V = -U := eq_neg_of_add_eq_zero_right (hz.trans z)
      exact (trace_slope_coordinate_iff _ U V hg.2.2.1 hv).mpr (Or.inr neg)
    have hw' := hw false
    rw [← eq] at hw'
    exact TransportAt.infinity (W := E.map (algebraMap K E.toAffine.FunctionField))
      (E := D) (hc c) h₁ h₂ h₃ (H false) (H true) hw' (hw true) e (hy z)

#print axioms transport_vertical_result
end Q484.Crystal
