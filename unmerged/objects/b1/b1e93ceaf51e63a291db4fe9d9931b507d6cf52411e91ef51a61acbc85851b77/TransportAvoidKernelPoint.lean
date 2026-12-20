import Q484.CrystalFull.TransportAvoidKernelRefine
import Q484.CrystalFull.TransportPlanePolynomial
namespace Q484.Crystal
open MvPolynomial Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 2800000
theorem transport_vertical_point (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p)
    {B U : Type u} [CommRing B] [CommRing U] [Algebra B U] (ρ : B →+* k)
    (W : WeierstrassCurve.Affine B) [Algebra W.CoordinateRing U] [IsScalarTower B W.CoordinateRing U]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (S Y : Bool → U) (hx : S false = pdLocX W U) (hy : S true = pdLocY W U)
    (he : E = W.map ρ)
    (h : TraceChartAction ρ S Y E E β)
    {Z : Type u} [CommRing Z] [Algebra U Z] (r : U) [IsLocalization.Away r Z]
    (v : Z →+* k) (vc : ∀ x, v (algebraMap U Z (algebraMap B U x)) = ρ x) :
    TraceOpenPullback S ρ Y E E β ∧
    ∃ j : Z →+* E.toAffine.FunctionField,
      (∀ b, j (algebraMap U Z (algebraMap B U b)) = algebraMap k E.toAffine.FunctionField (ρ b)) ∧
      (∀ b, j (algebraMap U Z (S b)) = traceFormulaCoords E.toAffine b) ∧
      ∀ b, j (algebraMap U Z (Y b)) = p (traceFormulaCoords E.toAffine b) := by
  let e := v.comp (algebraMap U Z)
  have ec : e.comp (algebraMap B U) = ρ := RingHom.ext vc
  have eq := (pdLocEquation W U).map e
  have hwe : (W.map (algebraMap B U)).map e = E.toAffine := by
    exact (WeierstrassCurve.map_map W (algebraMap B U) e).trans
      ((congrArg (fun a : B →+* k => WeierstrassCurve.map W a) ec).trans he.symm)
  rw [hwe] at eq
  let t : E.toAffine.Point := .some _ _ (E.toAffine.equation_iff_nonsingular.mp eq)
  have ht : t ≠ 0 := by unfold t; intro a; cases a
  have es : e ∘ S = affineCoords E.toAffine t := by
    funext b
    cases b
    · exact congrArg e hx
    · exact congrArg e hy
  obtain ⟨P,hP⟩ := transport_plane_affine W d
  let D : MvPolynomial Bool B := MvPolynomial.rename (![false,true] : Fin 2 → Bool) P
  have hd : d = aeval (traceRingCoords W) D := by
    unfold D
    rw [aeval_rename]
    have xy : traceRingCoords W ∘ (![false,true] : Fin 2 → Bool) = ![traceFrobX W,traceFrobY W] := by
      funext i
      fin_cases i <;> rfl
    rw [xy]
    exact hP.symm
  let b := e.comp (algebraMap W.CoordinateRing U)
  have bc (x : B) : b (algebraMap B W.CoordinateRing x) = ρ x := by
    unfold b
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
    exact vc x
  have bs : b ∘ traceRingCoords W = affineCoords E.toAffine t := by
    rw [← es]
    funext i
    cases i
    · exact congrArg e hx.symm
    · exact congrArg e hy.symm
  have htd : eval (affineCoords E.toAffine t) (MvPolynomial.map ρ D) ≠ 0 := by
    have nz : b d ≠ 0 := ((IsLocalization.Away.algebraMap_isUnit d (S:=U)).map e).ne_zero
    rw [hd,trace_eval_chart _ ρ b bc,bs] at nz
    rw [eval_map]
    exact nz
  have er : e r ≠ 0 := ((IsLocalization.Away.algebraMap_isUnit r (S:=Z)).map v).ne_zero
  exact ⟨trace_open_of_morphism ρ W d U S Y hx hy E E he β D hd t ht htd h,
    transport_vertical_refine E A β p hp ρ W d S Y hx hy he D hd t ht htd h r t e vc es ht er⟩
#print axioms transport_vertical_point
end Q484.Crystal
