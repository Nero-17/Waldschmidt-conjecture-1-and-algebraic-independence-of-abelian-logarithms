import Q484.Crystal.RefModelUTNat23
import Q484.Crystal.ExceptionNeroFirstCMShiftUTRef23

open CategoryTheory
namespace Q484.Crystal.NeroFirstCopy
universe u v u' v'
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true

theorem jointCMAction24 {C : Type u} [Category.{v} C] {M : Type u'} [Category.{v'} M]
    {K H : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    (red : M ⥤ C) (crys : Cᵒᵖ ⥤ ModuleCat.{0} K) (dR : Mᵒᵖ ⥤ ModuleCat.{0} K)
    (compare : red.op ⋙ crys ≅ dR)
    {S : M} {Y : C} (m : red.obj S ≅ Y)
    (yc : crys.obj (Opposite.op Y) ≃ₗ[K] H)
    (f : S ⟶ S) (c : Y ⟶ Y) (square : m.hom ≫ c = red.map f ≫ m.hom)
    (v π : K) (hv : v^2+v+1=0) (hp : π^2=v-1) :
    letI := firstCMCurveEllipticN7 v hv
    let W := firstCMCurve v
    let P := Classical.choose (firstCMShiftCover v hv)
    ∀ a : dR.obj (Opposite.op S) ≃ₗ[K]
      (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology,
    (∀ z, a ((dR.map f.op).hom z) = P.homologyMap () () (a z)) →
    let cm := localReference23 red crys dR compare m yc a
    let g := (traceTransportBasis W).equiv.trans cm.symm
    let V := traceAffineCoords W W (Classical.choose (firstCMShiftReal v hv)) () ()
    specialN7Read crys yc yc c = g.toLinearMap.comp (V.comp g.symm.toLinearMap) := by
  intro W P a read cm g V
  letI : (firstCMCurve v).IsElliptic := firstCMCurveEllipticN7 v hv
  let e := (traceTransportBasis W).equiv
  let Q := Classical.choose (firstCMShiftReal v hv)
  have hs : P.homologyMap () () = Q.homologyMap () () := firstCMShiftSame v π hv hp
  have hg (x : K × K) : cm (g x) = e x := cm.apply_symm_apply _
  apply LinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := g.surjective y
  apply cm.injective
  have h : cm (specialN7Read crys yc yc c (g x)) = P.homologyMap () () (cm (g x)) :=
    refModelUTNat23 red crys dR compare m yc a f c square _ read (g x)
  change cm (specialN7Read crys yc yc c (g x)) = cm (g (V (g.symm (g x))))
  rw [h, g.symm_apply_apply, hg, hg, hs]
  exact (e.apply_symm_apply (Q.homologyMap () () (e x))).symm

#print axioms jointCMAction24
end Q484.Crystal.NeroFirstCopy

