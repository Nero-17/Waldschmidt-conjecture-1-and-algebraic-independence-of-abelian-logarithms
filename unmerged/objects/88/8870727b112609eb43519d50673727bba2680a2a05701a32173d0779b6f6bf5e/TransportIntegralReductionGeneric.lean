import Q484.CrystalFull.TransportIntegralReductionReads
import Q484.CrystalFull.TransportIntegralReductionVertical
import Q484.CrystalFull.TransportIntegralReductionInject
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2600000
theorem transport_preimage_generic {k F : Type u} [Field k] [Field F] [Algebra k F]
    [DecidableEq F] [Infinite F] [IsAlgClosed F] (D : WeierstrassCurve F) [D.IsElliptic]
    [DecidableEq D.toAffine.FunctionField] (A : TraceAtlas D.toAffine) (q : F)
    [Algebra k D.toAffine.FunctionField] [IsScalarTower k F D.toAffine.FunctionField]
    (E : WeierstrassCurve.Affine k)
    (eqV : E.map (algebraMap k F) = (transportVertical q • D).toAffine) :
    let s := traceGenericX D.toAffine
    let t := traceGenericY D.toAffine - algebraMap F D.toAffine.FunctionField q
    ∃ (i : E.CoordinateRing →ₐ[k] D.toAffine.FunctionField)
      (j : pdInfinityRing E →ₐ[k] D.toAffine.FunctionField),
      Function.Injective i ∧ Function.Injective j ∧
      i (traceFrobX E) = s ∧ i (traceFrobY E) = t ∧
      j (traceFrobT E) = s/t ∧ j (traceFrobZ E) = t⁻¹ := by
  intro s t
  let V := E.map (algebraMap k F)
  have emb : ∃ f : pdAffineIntersection V →ₐ[F] D.toAffine.FunctionField,
      f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V)) = s ∧
      f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V)) = t ∧
      Function.Injective f := by
    unfold V
    rw [eqV]
    exact transport_reference_vertical D A q
  obtain ⟨f,fx,fy,hf⟩ := emb
  obtain ⟨a,b⟩ := transport_vertical_both V f hf
  obtain ⟨u,v⟩ := integral_reduce_pair E f hf
  let i := ((f.comp (IsScalarTower.toAlgHom F V.CoordinateRing (pdAffineIntersection V))).restrictScalars k).comp
    (traceCurveExtension E F).affine
  let j := ((f.comp (IsScalarTower.toAlgHom F (pdInfinityRing V) (pdAffineIntersection V))).restrictScalars k).comp
    (traceCurveExtension E F).infinity
  refine ⟨i,j,a.comp u,b.comp v,?_,?_,?_,?_⟩
  · exact (congrArg (fun x => f (algebraMap V.CoordinateRing (pdAffineIntersection V) x))
      (traceCurveExtension E F).x).trans fx
  · exact (congrArg (fun x => f (algebraMap V.CoordinateRing (pdAffineIntersection V) x))
      (traceCurveExtension E F).y).trans fy
  all_goals
    have eq : f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobZ V)) = t⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← fy,← map_mul,(pdOverlapIso_coordinates V).2.2.2,map_one]
  · refine (congrArg (fun x => f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) x))
      (traceCurveExtension E F).t).trans ?_
    have et : algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobT V) =
        algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V) *
          algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobZ V) :=
      (pdOverlapIso_coordinates V).2.2.1
    rw [et,map_mul,fx,eq,div_eq_mul_inv]
  · exact (congrArg (fun x => f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) x))
      (traceCurveExtension E F).z).trans eq
#print axioms transport_preimage_generic
end Q484.Crystal
