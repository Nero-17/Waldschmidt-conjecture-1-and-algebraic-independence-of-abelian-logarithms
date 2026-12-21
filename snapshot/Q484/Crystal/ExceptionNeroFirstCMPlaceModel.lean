import Q484.Crystal.ExceptionNeroFirstCMCommonPlace
import Q484.Crystal.ExceptionNeroFirstCMShiftDeltaN7
open IsLocalRing
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2500000
theorem firstCMPlaceModel {F L K : Type} [Field F] [Field L] [Field K]
    [Algebra F L] [CharZero K] (BV : ValuationSubring L) [CharP (ResidueField BV) 3]
    (σ : F →+* K) (lift : L →+* K) (hlift : ∀ a, lift (algebraMap F L a) = σ a)
    (w : F) (hw : w ^ 2 = -3) :
    let ζ := σ ((-w-1)/2)
    ζ^2 + ζ + 1 = 0 ∧ σ w = 1 + 2 * ζ^2 ∧
    ∃ u : BV, lift (u : L) = ζ ∧ (firstCMCurve u).Δ = 16 ∧
      (firstCMCurve u).IsElliptic ∧
      (firstCMCurve u).map (lift.comp BV.toSubring.subtype) = firstCMCurve ζ ∧
      (firstCMCurve u).map (residue BV) = ⟨0,0,0,-1,0⟩ ∧
      ∀ X : BV, residue BV (u^2 * (X+1)) = residue BV X + 1 := by
  intro ζ
  obtain ⟨u,h3,hz,hs,red,shift⟩ := firstCMCommonPlace BV σ lift hlift w hw
  have he : lift (u : L) = ζ := by
    unfold ζ
    rw [map_div₀,map_sub,map_neg,map_one,map_ofNat]
    linear_combination hz + hs / 2
  have hu : u^2 + u + 1 = 0 := by
    apply Subtype.ext
    apply lift.injective
    change lift ((u : L)^2 + (u : L) + 1) = lift 0
    rw [map_add,map_add,map_pow,map_one,map_zero]
    exact hz
  have hd := firstCMCurveDeltaN7 u hu
  rw [← he]
  refine ⟨hz,hs,u,rfl,hd,?_,?_,red,shift⟩
  · constructor
    rw [hd]
    apply (IsLocalRing.residue_ne_zero_iff_isUnit (16 : BV)).mp
    rw [map_ofNat]
    have h : (3 : ResidueField BV) = 0 := by simpa using (CharP.cast_eq_zero (ResidueField BV) 3)
    have h16 : (16 : ResidueField BV) = 1 := by linear_combination 5 * h
    rw [h16]
    exact one_ne_zero
  · rw [WeierstrassCurve.ext_iff]
    simp [firstCMCurve, RingHom.comp_apply] <;> rfl

#print axioms firstCMPlaceModel
end Q484.Crystal.NeroFirstCopy
