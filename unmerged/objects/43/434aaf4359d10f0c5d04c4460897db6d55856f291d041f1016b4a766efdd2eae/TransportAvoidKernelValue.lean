import Q484.CrystalFull.TransportAvoidKernelRational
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

include hc hp in
theorem transport_vertical_value (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map ι ∘ T) a)
    (Q : E.toAffine.Point) (P U : D.toAffine.Point)
    (hg : onGraph D.toAffine (fun j => MvPolynomial.map ρ (T (false,j)))
      (fun j => MvPolynomial.map ρ (T (true,j))) P U)
    (h : ∀ b, TransportAt v (A.τ Q (traceFormulaCoords E.toAffine b))
      (affineCoords D.toAffine P b)) (b : Bool) :
    TransportAt v (A.τ Q (p (traceFormulaCoords E.toAffine b))) (affineCoords D.toAffine U b) := by
  have H (f : MvPolynomial Bool O) : TransportAt v
      (A.τ Q (aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map ι f)))
      (eval (affineCoords D.toAffine P) (MvPolynomial.map ρ f)) := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.map_C,aeval_C,AlgHom.commutes,eval_C]
      exact hc c
    | add f g hf hg =>
      simp only [map_add]
      exact hf.add hg
    | mul_X f i hf =>
      simp only [map_mul,MvPolynomial.map_X,aeval_X,eval_X]
      exact hf.mul (h i)
  rw [transport_vertical_pull_formula A a p hp _ g b,map_div₀,hg.2.2.2 b]
  exact (H _).div (H _) (hg.2.1 b)

#print axioms transport_vertical_value
end Q484.Crystal
