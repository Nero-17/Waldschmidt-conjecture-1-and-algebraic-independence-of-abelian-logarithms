import Q484.Crystal.ExceptionNeroFirstCMShiftUTPlace23
import Q484.Crystal.LocalReference23

open CategoryTheory IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
universe u v u' v'
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency true

set_option maxRecDepth 16000 in
theorem firstCMShiftUTRef23 {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {F L K H : Type} [Field F] [Field L] [Field K] [Algebra F L] [CharZero L]
    [Algebra.IsAlgebraic ℚ L] [CharZero K] [AddCommGroup H] [Module K H]
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S₀ : M} {Y : C} (m₀ : red.obj S₀ ≅ Y)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3) :
    let v := σ ((-w-1)/2)
    let hv : v^2+v+1=0 := (firstCMPlaceModel BV σ lift hlift w hw).1
    ∀ (π : K), π^2=v-1 →
    letI := firstCMCurveEllipticN7 v hv
    let W := firstCMCurve v
    let P := Classical.choose (firstCMShiftCover v hv)
    ∀ a₀ : dR.obj (Opposite.op S₀) ≃ₗ[K]
      (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology,
    let cm := localReference23 red crys dR compare m₀ yc a₀
    let g := (traceTransportBasis W).equiv.trans cm.symm
    let V := traceAffineCoords W W (Classical.choose (firstCMShiftReal v hv)) () ()
    let U := g.toLinearMap.comp (V.comp g.symm.toLinearMap)
    (∀ x : crys.obj (Opposite.op Y), cm (yc x) =
      a₀ ((compare.hom.app (Opposite.op S₀)).hom ((crys.map m₀.hom.op).hom x))) ∧
    cm (U (g (1,0))) = P.homologyMap () () (cm (g (1,0))) ∧
    cm (U (g (0,1))) = P.homologyMap () () (cm (g (0,1))) := by
  intro v hv π hp W P a₀ cm g V U
  refine ⟨specialN7ComparisonApply red crys dR compare m₀ yc a₀, ?_⟩
  letI : (firstCMCurve v).IsElliptic := firstCMCurveEllipticN7 v hv
  let e := (traceTransportBasis W).equiv
  let Q := Classical.choose (firstCMShiftReal v hv)
  have hs : P.homologyMap () () = Q.homologyMap () () := firstCMShiftSame v π hv hp
  have hg (x : K × K) : cm (g x) = e x := cm.apply_symm_apply _
  have act (x : K × K) : cm (U (g x)) = P.homologyMap () () (cm (g x)) := by
    have hu : U (g x) = g (V x) := congrArg (fun t => g (V t)) (g.symm_apply_apply x)
    rw [hu, hg, hg, hs]
    exact e.apply_symm_apply (Q.homologyMap () () (e x))
  exact ⟨act (1,0),act (0,1)⟩

#print axioms firstCMShiftUTRef23
end Q484.Crystal.NeroFirstCopy
