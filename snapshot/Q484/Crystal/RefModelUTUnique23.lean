import Q484.Crystal.RefModel00Place

open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
universe u

theorem refModelUTUnique23 {F L K : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero K] (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3) (t : BV) (ht : lift (t : L) = σ ((-w-1)/2)) :
    t = Classical.choose (firstCMPlaceModel BV σ lift hlift w hw).2.2 := by
  apply Subtype.ext
  apply lift.injective
  exact ht.trans (Classical.choose_spec (firstCMPlaceModel BV σ lift hlift w hw).2.2).1.symm

theorem refModelUTModel23 {M : Type u} {F L K : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero K] (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w^2 = -3)
    (model : ∀ W : WeierstrassCurve.Affine BV, W.IsElliptic → M)
    (t : BV) (h : (firstCMCurve t).IsElliptic) (ht : lift (t : L) = σ ((-w-1)/2)) :
    model (firstCMCurve t) h =
      model (firstCMCurve (Classical.choose (firstCMPlaceModel BV σ lift hlift w hw).2.2))
        (Classical.choose_spec (firstCMPlaceModel BV σ lift hlift w hw).2.2).2.2.1 := by
  have he := refModelUTUnique23 BV σ lift hlift w hw t ht
  subst t
  rfl

#print axioms refModelUTUnique23
#print axioms refModelUTModel23
end Q484.Crystal.NeroFirstCopy
