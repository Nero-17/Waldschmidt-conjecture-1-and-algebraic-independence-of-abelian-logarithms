import Q484.CrystalFull.TransportTorsorVerticalSource25
import Q484.CrystalFull.TransportTorsorVerticalTarget25
namespace Q484.Crystal
open Q484.CrystalFull WeierstrassCurve.Affine MvPolynomial
set_option maxHeartbeats 2600000

theorem transport_torsor_vertical_chords25 {O K : Type*} [CommRing O] [Field K]
    [DecidableEq K] [Infinite K] [IsAlgClosed K]
    {E T : WeierstrassCurve K} [E.IsElliptic] [T.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq T.toAffine.FunctionField]
    [Algebra O E.toAffine.FunctionField]
    (ι : O →+* K) (tower : ∀ d, algebraMap O E.toAffine.FunctionField d =
      algebraMap K E.toAffine.FunctionField (ι d))
    (A : TraceAtlas E.toAffine) (B : TraceAtlas T.toAffine)
    (φ : E.toAffine.Point →+ T.toAffine.Point) [Finite φ.ker]
    (p : T.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A φ p) (Q : E.toAffine.Point) (hq : -φ Q ≠ 0) (c : K)
    (num den : Bool → MvPolynomial Bool O)
    (formula : ∀ b, p (traceFormulaCoords T.toAffine b) =
      aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map ι (num b)) /
      aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map ι (den b))) :
    let X := fun b => A.τ Q (traceFormulaCoords E.toAffine b)
    let t := A.τ Q (p (traceGenericX T.toAffine))
    let z := A.τ Q (p (traceGenericY T.toAffine))
    (E.map (algebraMap K E.toAffine.FunctionField)).toAffine.Equation
      (traceGenericX E.toAffine) (traceGenericY E.toAffine) ∧
    traceGenericY E.toAffine - algebraMap K E.toAffine.FunctionField c ≠ 0 ∧
    chordEquations (E.map (algebraMap K E.toAffine.FunctionField))
      (traceGenericX E.toAffine) (traceGenericY E.toAffine)
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine Q false))
      (algebraMap K E.toAffine.FunctionField (affineCoords E.toAffine Q true))
      (X false) (X true) ∧
    chordEquations (T.map (algebraMap K E.toAffine.FunctionField)) t z
      (algebraMap K E.toAffine.FunctionField (affineCoords T.toAffine (-φ Q) false))
      (algebraMap K E.toAffine.FunctionField (affineCoords T.toAffine (-φ Q) true))
      (p (traceGenericX T.toAffine)) (p (traceGenericY T.toAffine)) ∧
    t = aeval X (num false) / aeval X (den false) ∧
    z = aeval X (num true) / aeval X (den true) := by
  intro X t z
  have hQ : Q ≠ 0 := fun h => hq (by rw [h,map_zero,neg_zero])
  obtain ⟨src,hn,first⟩ := transport_torsor_vertical_source25 A Q hQ c
  have last := transport_torsor_vertical_target25 A B φ p hp Q hq
  have poly (f : MvPolynomial Bool O) :
      A.τ Q (aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map ι f)) = aeval X f := by
    induction f using MvPolynomial.induction_on with
    | C d =>
      simp only [MvPolynomial.map_C,aeval_C,(A.τ Q).commutes,tower]
    | add f g hf hg => simp only [map_add,hf,hg]
    | mul_X f b hf =>
      simp only [map_mul,MvPolynomial.map_X,aeval_X,hf]
      rfl
  have ratio (b : Bool) : A.τ Q (p (traceFormulaCoords T.toAffine b)) =
      aeval X (num b) / aeval X (den b) := by
    rw [formula,map_div₀,poly,poly]
  exact ⟨src,hn,first,last,ratio false,ratio true⟩

#print axioms transport_torsor_vertical_chords25
end Q484.Crystal
