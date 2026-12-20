import Q484.CrystalFull.TransportAvoidKernelAt
import Q484.CrystalFull.LiftFunctionField
import Q484.Crystal.TraceAtlasChord
import Q484.Crystal.TraceFormulaCompose
namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial Filter WeierstrassCurve.Affine
variable {O M k K : Type*} [CommRing O] [Field M] [Field k] [Field K]
    [DecidableEq K] [Infinite K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    (A : TraceAtlas E.toAffine)
    (a : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A a p)
include hp
set_option maxHeartbeats 1200000

theorem transport_vertical_pull_formula (T : Bool × Bool → MvPolynomial Bool K)
    (g : represents E T a) (b : Bool) : p (traceFormulaCoords E.toAffine b) =
      aeval (traceFormulaCoords E.toAffine) (T (false,b)) /
      aeval (traceFormulaCoords E.toAffine) (T (true,b)) := by
  letI : Infinite E.toAffine.Point := infinite_affine_points _
  apply trace_function_injective A.F A.regular
  apply Germ.coe_eq.mpr
  unfold tracePullEval at hp
  unfold represents at g
  filter_upwards [hp,g,trace_rational_formula A (T (false,b)) (T (true,b))] with P h u w
  have e := (u.2.2.2 b).trans (w (u.2.1 b)).symm
  cases b
  · exact h.1.trans e
  · exact h.2.trans e

theorem transport_vertical_undo [Finite a.ker] (Q : E.toAffine.Point)
    (z : E.toAffine.FunctionField) : A.τ Q (p (A.τ (-a Q) z)) = p z := by
  letI : Infinite E.toAffine.Point := infinite_affine_points _
  apply trace_function_injective A.F A.regular
  apply Germ.coe_eq.mpr
  have shift : Tendsto (fun R => R+Q) cofinite cofinite :=
    (show Function.Injective (fun R => R+Q) from fun _ _ e => add_right_cancel e).tendsto_cofinite
  filter_upwards [shift.eventually (trace_formula_all A A a p hp (A.τ (-a Q) z)),
    trace_formula_all A A a p hp z] with P h g
  change (A.F (P+Q) _).coeff 0 = (A.F (a (P+Q)) _).coeff 0 at h
  rw [A.translate,map_add,add_neg_cancel_right] at h
  change (A.F P (A.τ Q _)).coeff 0 = (A.F P (p z)).coeff 0
  rw [A.translate]
  exact h.trans g.symm

theorem transport_vertical_output_chord [Finite a.ker] (Q : E.toAffine.Point)
    (hq : -a Q ≠ 0) :
    chordEquations (E.map (algebraMap K E.toAffine.FunctionField))
      (A.τ Q (p (traceGenericX E.toAffine))) (A.τ Q (p (traceGenericY E.toAffine)))
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine (-a Q) false))
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine (-a Q) true))
      (p (traceGenericX E.toAffine)) (p (traceGenericY E.toAffine)) := by
  have aux (U : E.toAffine.Point) (hu : U ≠ 0) :
      chordEquations (E.map (algebraMap K E.toAffine.FunctionField))
      (A.τ Q (p (traceGenericX E.toAffine))) (A.τ Q (p (traceGenericY E.toAffine)))
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine U false))
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine U true))
      (A.τ Q (p (A.τ U (traceGenericX E.toAffine))))
      (A.τ Q (p (A.τ U (traceGenericY E.toAffine)))) := by
    cases U with
    | zero => exact (hu rfl).elim
    | some x y h =>
      exact trace_map_chord E ((A.τ Q).comp p) _ _ _ _ x y (trace_atlas_chord A x y h)
  have h := aux _ hq
  rw [transport_vertical_undo A a p hp,transport_vertical_undo A a p hp] at h
  exact h
#print axioms transport_vertical_output_chord
end Q484.Crystal
