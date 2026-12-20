import Q484.HeightFull.OrbitCoverCenterLines
import Q484.CrystalFull.JetModelSlopePeriod
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.Height
open scoped Classical

theorem chosenTowerSlopeShort {k F : Type} [Field k] [DecidableEq k] [Field F] [CharZero F]
    [DecidableEq F] {N : ℕ} (D : WeierstrassCurve k) (M : WeierstrassCurve F)
    (χ : M.toAffine.Point ≃+ D.toAffine.Point) (b : M.toAffine.Point → F)
    (law : JetModelSlopeLaw M M (AddEquiv.refl (killedBy N M.toAffine.Point)) b) :
    JetModelSlopeLaw D M (centerRestrict N χ) (b ∘ χ.symm) := by
  intro T U ht hu nt nu sep
  have h (a : D.toAffine.Point) (ha : N • a = 0) :
      jetLabelPoint (centerRestrict N χ) a = χ.symm a := by
    rw [jetLabelPoint_val _ a ha]
    rfl
  have ht' : N • χ.symm T = 0 := by rw [← map_nsmul,ht,map_zero]
  have hu' : N • χ.symm U = 0 := by rw [← map_nsmul,hu,map_zero]
  have sep' := jetModelSlope_sep D M (centerRestrict N χ) T U ht hu nt nu sep
  rw [h T ht,h U hu] at sep' ⊢
  have out := law _ _ ht' hu' (fun hh => nt (χ.symm.injective (hh.trans (map_zero χ.symm).symm))) (fun hh => nu (χ.symm.injective (hh.trans (map_zero χ.symm).symm))) sep'
  rw [jetLabelPoint_val _ _ ht',jetLabelPoint_val _ _ hu'] at out
  simp only [Function.comp_apply,map_add]
  exact out

#print axioms chosenTowerSlopeShort
end Q484.Signed.Direct

