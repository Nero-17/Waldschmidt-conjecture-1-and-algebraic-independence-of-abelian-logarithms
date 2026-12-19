import Q484.Crystal.ExceptionNeroFirstCMPlaceModel

open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency true

theorem firstCMShiftRealPlaceN7 {F L K : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero K] (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w ^ 2 = -3) :
    let z := Classical.choose (firstCMPlaceModel BV σ lift hlift w hw).2.2
    residue BV z = 1 ∧ lift (z : L) = σ ((-w-1)/2) ∧ z^2+z+1=0 := by
  intro z
  have he : lift (z : L) = σ ((-w-1)/2) :=
    (Classical.choose_spec (firstCMPlaceModel BV σ lift hlift w hw).2.2).1
  have hz : z^2+z+1=0 := by
    apply Subtype.ext
    apply lift.injective
    change lift ((z : L)^2 + (z : L) + 1) = lift 0
    rw [map_add,map_add,map_pow,map_one,map_zero,he]
    exact (firstCMPlaceModel BV σ lift hlift w hw).1
  refine ⟨?_,he,hz⟩
  have hr := congrArg (residue BV) hz
  rw [map_add,map_add,map_pow,map_one,map_zero] at hr
  have h3 : (3 : ResidueField BV) = 0 := by
    simpa using CharP.cast_eq_zero (ResidueField BV) 3
  have sq : (residue BV z - 1)^2 = 0 := by
    linear_combination hr - residue BV z * h3
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp sq)

#print axioms firstCMShiftRealPlaceN7
end Q484.Crystal.NeroFirstCopy
