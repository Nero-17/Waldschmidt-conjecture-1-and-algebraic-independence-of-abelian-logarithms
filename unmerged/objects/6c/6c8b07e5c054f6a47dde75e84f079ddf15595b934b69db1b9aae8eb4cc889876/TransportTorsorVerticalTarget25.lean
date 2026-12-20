import Q484.Crystal.TraceAtlasChord
import Q484.Crystal.TraceSepFactor

namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.Crystal
set_option maxHeartbeats 420000
set_option backward.isDefEq.respectTransparency true

private theorem vertical_target_map25 {K M : Type*} [Field K] [DecidableEq K]
    [Infinite K] [IsAlgClosed K] [Field M] [Algebra K M]
    {T : WeierstrassCurve K} [T.IsElliptic] [DecidableEq T.toAffine.FunctionField]
    (B : TraceAtlas T.toAffine) (f : T.toAffine.FunctionField →ₐ[K] M)
    (U : T.toAffine.Point) (hu : U ≠ 0) :
    chordEquations (T.map (algebraMap K M))
      (f (traceGenericX T.toAffine)) (f (traceGenericY T.toAffine))
      (algebraMap K M (affineCoords T.toAffine U false))
      (algebraMap K M (affineCoords T.toAffine U true))
      (f (B.τ U (traceGenericX T.toAffine))) (f (B.τ U (traceGenericY T.toAffine))) := by
  cases U with
  | zero => exact (hu rfl).elim
  | some x y h =>
    exact trace_map_chord T f (traceGenericX T.toAffine) (traceGenericY T.toAffine)
      (B.τ (.some x y h) (traceGenericX T.toAffine))
      (B.τ (.some x y h) (traceGenericY T.toAffine)) x y (trace_atlas_chord B x y h)

theorem transport_torsor_vertical_target25 {K : Type*} [Field K] [DecidableEq K]
    [Infinite K] [IsAlgClosed K]
    {E T : WeierstrassCurve K} [E.IsElliptic] [T.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq T.toAffine.FunctionField]
    (A : TraceAtlas E.toAffine) (B : TraceAtlas T.toAffine)
    (φ : E.toAffine.Point →+ T.toAffine.Point) [Finite φ.ker]
    (p : T.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A φ p) (Q : E.toAffine.Point) (hq : -φ Q ≠ 0) :
    chordEquations (T.map (algebraMap K E.toAffine.FunctionField))
      (A.τ Q (p (traceGenericX T.toAffine))) (A.τ Q (p (traceGenericY T.toAffine)))
      (algebraMap K E.toAffine.FunctionField (affineCoords T.toAffine (-φ Q) false))
      (algebraMap K E.toAffine.FunctionField (affineCoords T.toAffine (-φ Q) true))
      (p (traceGenericX T.toAffine)) (p (traceGenericY T.toAffine)) := by
  let f : T.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField := (A.τ Q).comp p
  have cancel : (B.τ (φ Q)).comp (B.τ (-φ Q)) = AlgHom.id K T.toAffine.FunctionField :=
    (B.add (φ Q) (-φ Q)).symm.trans ((congrArg B.τ (add_neg_cancel (φ Q))).trans B.zero)
  have undo (z : T.toAffine.FunctionField) : f (B.τ (-φ Q) z) = p z :=
    (trace_pull_translate A B φ p hp Q (B.τ (-φ Q) z)).trans
      (congrArg p (congrArg (fun g : T.toAffine.FunctionField →ₐ[K] T.toAffine.FunctionField =>
        g z) cancel))
  have h := vertical_target_map25 (K:=K) (M:=E.toAffine.FunctionField) (T:=T) B f (-φ Q) hq
  rw [undo (traceGenericX T.toAffine),undo (traceGenericY T.toAffine)] at h
  exact h

#print axioms transport_torsor_vertical_target25
end Q484.Crystal

