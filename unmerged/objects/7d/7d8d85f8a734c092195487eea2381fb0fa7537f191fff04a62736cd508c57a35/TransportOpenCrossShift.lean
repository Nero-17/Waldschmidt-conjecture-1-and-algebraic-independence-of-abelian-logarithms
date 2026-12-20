import Q484.CrystalFull.TransportOpenCross
import Q484.CrystalFull.TransportAvoidKernelRational
namespace Q484.Crystal
open Q484.CrystalFull MvPolynomial Filter
set_option maxHeartbeats 1800000
variable {O k K : Type*} [CommRing O] [Field k] [Field K]
    [DecidableEq K] [Infinite K] [IsAlgClosed K]
    {E : WeierstrassCurve K} [E.IsElliptic] [DecidableEq E.toAffine.FunctionField]
    {D : WeierstrassCurve k} [D.IsElliptic]
    [Algebra O E.toAffine.FunctionField]
    {R : Subalgebra O E.toAffine.FunctionField}
    [DecidableEq k] [IsAlgClosed k] [Infinite k] [DecidableEq D.toAffine.FunctionField]

theorem transport_open_cross_shift (ι : O →+* K) (ρ : O →+* k)
    (v : R →+* D.toAffine.FunctionField)
    (hc : ∀ c : O, ∃ z : R, z.val = algebraMap K E.toAffine.FunctionField (ι c) ∧ v z =
      (algebraMap k D.toAffine.FunctionField (ρ c)))
    (A : TraceAtlas E.toAffine) (a : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[K] E.toAffine.FunctionField)
    (hp : tracePullEval A a p)
    (B : TraceAtlas D.toAffine) (β : AddMonoid.End D.toAffine.Point)
    (q : D.toAffine.FunctionField →ₐ[k] D.toAffine.FunctionField)
    (hq : tracePullEval B β q)
    (T : Bool × Bool → MvPolynomial Bool O)
    (g : represents E (MvPolynomial.map ι ∘ T) a)
    (gb : represents D (MvPolynomial.map ρ ∘ T) β)
    (c : O) (x y : R)
    (hx : x.val = traceGenericX E.toAffine)
    (hy : y.val = traceGenericY E.toAffine - algebraMap K E.toAffine.FunctionField (ι c))
    (vx : v x = traceGenericX D.toAffine)
    (vy : v y = traceGenericY D.toAffine - algebraMap k D.toAffine.FunctionField (ρ c)) :
    TransportAt v (p (traceGenericY E.toAffine) - algebraMap K E.toAffine.FunctionField (ι c))
      (q (traceGenericY D.toAffine) - algebraMap k D.toAffine.FunctionField (ρ c)) := by
  have hc' (i : O) : TransportAt v (algebraMap K E.toAffine.FunctionField (ι i))
      (algebraMap k D.toAffine.FunctionField (ρ i)) := by
    obtain ⟨z,hz,ez⟩ := hc i
    rw [← hz,← ez]
    exact TransportAt.of_mem v z
  have h (b : Bool) : TransportAt v (traceFormulaCoords E.toAffine b)
      (traceFormulaCoords D.toAffine b) := by
    cases b
    · have r := TransportAt.of_mem v x
      rw [hx,vx] at r
      exact r
    · have r := (TransportAt.of_mem v y).add (hc' c)
      rw [hy,vy,sub_add_cancel,sub_add_cancel] at r
      exact r
  exact (transport_open_cross_pull ι ρ v hc' A a p hp B β q hq T g gb h true).sub (hc' c)
#print axioms transport_open_cross_shift
end Q484.Crystal
