import Q484.Crystal.ExceptionNeroFirstPeriodMark
import Q484.Crystal.ExceptionNeroFirstPeriodMarkChange
import Q484.Crystal.ExceptionNeroFirstPeriodMarkModel

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 2200000

theorem firstPeriodMarkActual {L : Type*} [Field L] [DecidableEq L] [Infinite L]
    [IsAlgClosed L] {F : WeierstrassCurve.Affine L}
    (V W : WeierstrassCurve L) [F.IsElliptic] [V.IsElliptic] [W.IsElliptic]
    [DecidableEq F.FunctionField] [DecidableEq V.toAffine.FunctionField]
    [DecidableEq W.toAffine.FunctionField]
    (A : TraceAtlas F) (B : TraceAtlas V.toAffine) (D : TraceAtlas W.toAffine)
    (q : F.Point →+ V.toAffine.Point) (β : F.Point →+ W.toAffine.Point)
    [Fintype (Multiplicative q.ker)] [Finite q.ker]
    [Fintype (Multiplicative β.ker)] [Finite β.ker]
    (p : V.toAffine.FunctionField →ₐ[L] F.FunctionField) (ep : tracePullEval A q p)
    (r : W.toAffine.FunctionField →ₐ[L] F.FunctionField) (er : tracePullEval A β r)
    (dp : letI := p.toRingHom.toAlgebra
          Module.finrank V.toAffine.FunctionField F.FunctionField = Nat.card q.ker)
    (dr : letI := r.toRingHom.toAlgebra
          Module.finrank W.toAffine.FunctionField F.FunctionField = Nat.card β.ker)
    (hk : q.ker = β.ker) (sq : Function.Surjective q) (sb : Function.Surjective β) :
    ∃ (b : V.toAffine.Point ≃+ W.toAffine.Point) (v : VariableChange L),
      v • V = W ∧ (∀ P, b (q P) = β P) ∧
      (∀ x, x ≠ 0 →
        affineCoords W.toAffine (b x) false = traceChangeX v (affineCoords V.toAffine x false) ∧
        affineCoords W.toAffine (b x) true = traceChangeY v (affineCoords V.toAffine x false)
          (affineCoords V.toAffine x true)) ∧
      ∀ b' : V.toAffine.Point ≃+ W.toAffine.Point, (∀ P, b' (q P) = β P) → b' = b := by
  obtain ⟨b,hb,uniq⟩ := firstPeriodMark q β sq sb hk
  obtain ⟨u,c,s,t,hu,h⟩ := firstPeriodMarkCoordinates A B D q β p ep r er dp dr hk
  obtain ⟨v,hv,coord⟩ := firstPeriodMarkModel V W q β sb hk u c s t hu h
  refine ⟨b,v,hv,hb,?_,uniq⟩
  intro x hx
  obtain ⟨P,rfl⟩ := sq x
  rw [hb]
  exact coord P hx

#print axioms firstPeriodMarkActual
end Q484.Crystal.NeroFirstCopy
