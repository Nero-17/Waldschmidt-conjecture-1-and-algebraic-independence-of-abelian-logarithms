import Q484.CrystalFull.TransportAvoidKernelMatch
import Q484.Crystal.TraceLocalizationFormula
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 2800000
theorem transport_vertical_dense (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p)
    {B U : Type u} [CommRing B] [CommRing U] [Algebra B U] (ρ : B →+* k)
    (W : WeierstrassCurve.Affine B) [Algebra W.CoordinateRing U] [IsScalarTower B W.CoordinateRing U]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (S Y : Bool → U) (hx : S false = pdLocX W U) (hy : S true = pdLocY W U)
    (h : TraceOpenPullback S ρ Y E E β)
    (F : U →+* E.toAffine.FunctionField)
    (hf : ∀ b, F (algebraMap B U b) = algebraMap k E.toAffine.FunctionField (ρ b))
    (hs : F ∘ S = traceFormulaCoords E.toAffine) :
    ∀ b, F (Y b) = p (traceFormulaCoords E.toAffine b) := by
  letI : Infinite E.toAffine.Point := infinite_affine_points _
  choose P Q hQ hP using fun b => traceLocalizationGen W U d S hx hy (Y b)
  have rep := trace_formula_of_pullback S ρ Y E E β h P Q (fun b => ⟨hQ b,hP b⟩)
  have ev (T : MvPolynomial Bool B) : F (aeval S T) =
      aeval (traceFormulaCoords E.toAffine) (MvPolynomial.map ρ T) := by
    rw [trace_eval_chart S ((algebraMap k E.toAffine.FunctionField).comp ρ) F hf,hs]
    rw [aeval_def,eval₂_map]
    rfl
  intro b
  have hn := ((hQ b).map F).ne_zero
  have he := congrArg F (hP b)
  rw [map_mul,ev,ev] at he
  rw [ev] at hn
  rw [(eq_div_iff hn).mpr he]
  apply trace_function_injective A.F A.regular
  apply Germ.coe_eq.mpr
  unfold tracePullEval at hp
  filter_upwards [hp,rep,trace_rational_formula A (MvPolynomial.map ρ (P b)) (MvPolynomial.map ρ (Q b))] with x hx' hr hq
  rw [eval_map,eval_map] at hq
  have eq := (hq (hr.2.2 b).1).trans (hr.2.2 b).2.symm
  cases b
  · exact eq.trans hx'.1.symm
  · exact eq.trans hx'.2.symm
#print axioms transport_vertical_dense
end Q484.Crystal
