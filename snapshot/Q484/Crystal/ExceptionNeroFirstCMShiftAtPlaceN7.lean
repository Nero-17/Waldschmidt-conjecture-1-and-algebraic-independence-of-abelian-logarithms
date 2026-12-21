import Q484.Crystal.ExceptionNeroFirstCMShiftLiftN7
import Q484.Crystal.ExceptionNeroFirstCMShiftSpecialN7
import Q484.Crystal.ExceptionNeroFirstCMPlaceModel
open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftAtPlace {F L K : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero K] (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    [DecidableEq (ResidueField BV)] [IsAlgClosed (ResidueField BV)] [Infinite (ResidueField BV)]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w ^ 2 = -3)
    (D : WeierstrassCurve (ResidueField BV)) [D.IsElliptic]
    (hD : D = ⟨0,0,0,-1,0⟩) (i : ResidueField BV) (hi : i^2 = -1) :
    let ζ := σ ((-w-1)/2)
    let hz := (firstCMPlaceModel BV σ lift hlift w hw).1
    letI : (firstCMCurve ζ).IsElliptic := firstCMCurveEllipticN7 ζ hz
    letI : Algebra BV K := (lift.comp BV.toSubring.subtype).toAlgebra
    let P := Classical.choose (firstCMShiftCover ζ hz)
    ∃ z : BV, lift (z : L) = ζ ∧ z^2+z+1=0 ∧ (firstCMCurve z).IsElliptic ∧
      let W := firstCMCurve z
      ∃ (Q : PrimitiveCover BV W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) Unit Unit (Unit ⊕ Unit))
        (f : D.toAffine.CoordinateRing →ₐ[ResidueField BV] D.toAffine.CoordinateRing)
        (g : pdInfinityRing D.toAffine →ₐ[ResidueField BV] pdInfinityRing D.toAffine),
        firstCMShiftIsLift W (firstCMCurve ζ) (Q.left.f ()) (Q.right.f ()) (P.left.f ()) (P.right.f ()) ∧
        firstCMShiftIsLift W D.toAffine (Q.left.f ()) (Q.right.f ()) f g ∧
        f (traceFrobX D.toAffine) = traceFrobX D.toAffine + 1 ∧ f (traceFrobY D.toAffine) = traceFrobY D.toAffine ∧
        g (traceFrobT D.toAffine) = traceFrobT D.toAffine + traceFrobZ D.toAffine ∧ g (traceFrobZ D.toAffine) = traceFrobZ D.toAffine ∧
        ∀ x y (h : D.toAffine.Nonsingular x y), ∃ h',
          (specialN7ZetaEnd D hD).val (.some x y h) = .some (x+1) y h' := by
  intro ζ hz
  letI : (firstCMCurve ζ).IsElliptic := firstCMCurveEllipticN7 ζ hz
  letI : Algebra BV K := (lift.comp BV.toSubring.subtype).toAlgebra
  intro P
  obtain ⟨z,he,hd,ell,_,_,_⟩ := (firstCMPlaceModel BV σ lift hlift w hw).2.2
  have hu : z^2 + z + 1 = 0 := by
    apply Subtype.ext
    apply lift.injective
    change lift ((z : L)^2 + (z : L) + 1) = lift 0
    rw [map_add,map_add,map_pow,map_one,map_zero,he]
    exact hz
  have unit : IsUnit (16 : BV) := by
    apply (residue_ne_zero_iff_isUnit (16 : BV)).mp
    rw [map_ofNat]
    have h : (3 : ResidueField BV) = 0 := by simpa using CharP.cast_eq_zero (ResidueField BV) 3
    have e : (16 : ResidueField BV) = 1 := by linear_combination 5 * h
    rw [e]
    exact one_ne_zero
  obtain ⟨Q,f,g,hk,hr,hx,hy,ht,hz'⟩ :=
    firstCMShiftLift z hu unit ζ hz he D.toAffine hD
  exact ⟨z,he,hu,ell,Q,f,g,hk,hr,hx,hy,ht,hz',(specialN7EndCoords D hD i hi).1⟩
#print axioms firstCMShiftAtPlace
end Q484.Crystal.NeroFirstCopy