import Q484.CrystalFull.TransportAvoidKernelDense
import Q484.Crystal.TraceTwoOpen
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 2800000
theorem transport_vertical_chart (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p)
    {B U : Type u} [CommRing B] [CommRing U] [Algebra B U] (ρ : B →+* k)
    (W : WeierstrassCurve.Affine B) [Algebra W.CoordinateRing U] [IsScalarTower B W.CoordinateRing U]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (S Y : Bool → U) (hx : S false = pdLocX W U) (hy : S true = pdLocY W U)
    (he : E = W.map ρ)
    (D : MvPolynomial Bool B) (hd : d = aeval (traceRingCoords W) D)
    (t : E.toAffine.Point) (ht : t ≠ 0)
    (htd : eval (affineCoords E.toAffine t) (MvPolynomial.map ρ D) ≠ 0)
    (h : TraceChartAction ρ S Y E E β) :
    ∃ F : U →+* E.toAffine.FunctionField,
      (∀ b, F (algebraMap B U b) = algebraMap k E.toAffine.FunctionField (ρ b)) ∧
      F ∘ S = traceFormulaCoords E.toAffine ∧
      ∀ b, F (Y b) = p (traceFormulaCoords E.toAffine b) := by
  letI : Infinite E.toAffine.Point := infinite_affine_points _
  have ho := trace_open_of_morphism ρ W d U S Y hx hy E E he β D hd t ht htd h
  let i := (algebraMap k E.toAffine.FunctionField).comp ρ
  have eq : W.map i = E.toAffine.map (algebraMap k E.toAffine.FunctionField) := by
    change WeierstrassCurve.map W i = WeierstrassCurve.map E (algebraMap k E.toAffine.FunctionField)
    exact (WeierstrassCurve.map_map W ρ (algebraMap k E.toAffine.FunctionField)).symm.trans (congrArg (fun Z : WeierstrassCurve k => Z.map (algebraMap k E.toAffine.FunctionField)) he.symm)
  have hgen : (W.map i).Equation (traceGenericX E.toAffine) (traceGenericY E.toAffine) := by
    rw [eq]
    exact (trace_generic_nonsingular E.toAffine).1
  obtain ⟨v,hv,vx,vy,hl⟩ := traceLocalizationEval i W d U _ _ hgen
  have coords : v ∘ traceRingCoords W = traceFormulaCoords E.toAffine := by
    funext b
    cases b
    · exact vx
    · exact vy
  have nz : v d ≠ 0 := by
    rw [hd,trace_eval_chart _ i v hv,coords]
    obtain ⟨x,hx',ex⟩ := ((affine_polynomial_cofinite _ _ t ht htd).and
      (trace_polynomial_formula A (MvPolynomial.map ρ D))).exists
    intro hz
    have z : aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map ρ D) = 0 := by
      rw [aeval_def,eval₂_map]
      exact hz
    apply hx'.2
    rw [← ex,z,map_zero]
    rfl
  obtain ⟨F,hF,fx,fy⟩ := hl nz
  have hs : F ∘ S = traceFormulaCoords E.toAffine := by
    funext b
    cases b
    · exact (congrArg F hx).trans fx
    · exact (congrArg F hy).trans fy
  exact ⟨F,hF,hs,transport_vertical_dense E A β p hp ρ W d S Y hx hy ho F hF hs⟩
#print axioms transport_vertical_chart
end Q484.Crystal
