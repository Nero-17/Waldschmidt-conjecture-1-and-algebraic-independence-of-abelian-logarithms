import Q484.Crystal.RefModelUTJoin23
import Q484.Crystal.RefModel00Generic

open CategoryTheory IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
universe u v u' v'
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true

theorem refModelUTFrame23 {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {F L k K H : Type} [Field F] [Field L] [Field k] [Field K] [Algebra F L]
    [Algebra k K] [CharZero L] [Algebra.IsAlgebraic ℚ L] [CharZero K]
    [AddCommGroup H] [Module K H]
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3)
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dr : Mᵒᵖ ⥤ ModuleCat.{0} k)
    (compare : red.op ⋙ crys ≅ dr ⋙ specialN7Extend k K)
    (special : WeierstrassCurve.Affine (ResidueField BV) → C)
    (model : ∀ W : WeierstrassCurve.Affine BV, W.IsElliptic → M)
    (fiber : ∀ W h, red.obj (model W h) ≅ special (W.map (residue BV)))
    (frame : ∀ W h, dr.obj (Opposite.op (model W h)) ≃ₗ[k] (k × k))
    {Y : C} (mark : special ⟨0,0,0,-1,0⟩ ≅ Y)

    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H) :
    let v := σ ((-w-1)/2)
    let hv : v^2+v+1=0 := (firstCMPlaceModel BV σ lift hlift w hw).1
    letI := firstCMCurveEllipticN7 v hv
    let W := firstCMCurve v
    let P := Classical.choose (firstCMShiftCover v hv)
    ∃ t : BV, ∃ h : (firstCMCurve t).IsElliptic,
      lift (t : L) = v ∧ (firstCMCurve t).Δ = 16 ∧
      (∀ X : BV, residue BV (t^2 * (X+1)) = residue BV X + 1) ∧
    ∃ m₀ : red.obj (model (firstCMCurve t) h) ≅ Y,
    ∃ a₀ : (dr ⋙ specialN7Extend k K).obj (Opposite.op (model (firstCMCurve t) h)) ≃ₗ[K]
      (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology,
    ∀ (π : K), π^2=v-1 →
    let cm := localReference23 red crys (dr ⋙ specialN7Extend k K) compare m₀ yc a₀
    let g := (traceTransportBasis W).equiv.trans cm.symm
    let V := traceAffineCoords W W (Classical.choose (firstCMShiftReal v hv)) () ()
    let U := g.toLinearMap.comp (V.comp g.symm.toLinearMap)
    (∀ x : crys.obj (Opposite.op Y), cm (yc x) =
      a₀ ((compare.hom.app (Opposite.op (model (firstCMCurve t) h))).hom ((crys.map m₀.hom.op).hom x))) ∧
    cm (U (g (1,0))) = P.homologyMap () () (cm (g (1,0))) ∧
    cm (U (g (0,1))) = P.homologyMap () () (cm (g (0,1))) :=
  refModelUTJoin23 BV σ lift hlift w hw red crys dr compare special model fiber
    (refModel00Generic BV lift dr model frame) mark yc

#print axioms refModelUTFrame23
end Q484.Crystal.NeroFirstCopy
