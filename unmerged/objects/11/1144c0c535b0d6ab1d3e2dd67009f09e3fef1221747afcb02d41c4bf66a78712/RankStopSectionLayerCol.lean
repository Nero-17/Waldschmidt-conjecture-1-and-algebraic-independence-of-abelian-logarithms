import Q484.HeightFull.RankStopSectionTorsionCenter
import Q484.Height.FibreRealization
namespace Q484.Height
variable {I U X A L : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup X]
  [AddCommGroup A] [Field L] {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
theorem rankStopSectionLayerCol {N : ℕ}
    (π : ∀ j, H j →+ A) (ι : ∀ j, Additive Lˣ →+ H j)
    (hex : ∀ j y, π j y = 0 ↔ ∃ z, ι j z = y)
    (inj : ∀ j, Function.Injective (ι j)) (φ : X ≃+ fibreGroup π)
    (tower : U →+ X) (basis : killedBy N U ≃+ TorsionCoords I N)
    (β : killedBy N A ≃+ ZMod N × ZMod N)
    (δ : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (hproj : ∀ z, (basis z).1 = coordinateKilledBy N I β
      (torsionProjection N (realizedProjection π φ) (torsionProjection N tower z)))
    (htor : ∀ z w, torsionProjection N tower z =
      torsionProjection N (realizedInjection π ι hex φ) w →
      (basis z).2 = coordinateKilledBy N (PairIndex I) δ w)
    (x : killedBy N U) (hx : (basis x).1 = 0) (j : PairIndex I) :
    realizedComponent π φ j (tower x.val) = ι j (δ.symm ((basis x).2 j)).val := by
  have h := (coordinateKilledBy N I β).injective ((hproj x).symm.trans
    (hx.trans (map_zero _).symm))
  have hz : fibreProjection π (φ (tower x.val)) = 0 := congrArg Subtype.val h
  obtain ⟨w,hw⟩ := (fibre_exact π ι hex _).mp hz
  have hn : N • w = 0 := by
    apply fibreInjection_injective π ι hex inj
    rw [map_nsmul,hw,map_zero,← map_nsmul,← map_nsmul,show N • x.val = 0 from x.property,
      map_zero,map_zero]
  have ht := htor x ⟨w,hn⟩ (by
    apply Subtype.ext
    change tower x.val = φ.symm (fibreInjection π ι hex w)
    rw [hw,φ.symm_apply_apply])
  rw [ht]
  change fibreComponent π j (φ (tower x.val)) = ι j (δ.symm (δ
    (⟨w j,congrFun hn j⟩ : killedBy N (Additive Lˣ)))).val
  rw [← hw,δ.symm_apply_apply]
  rfl
#print axioms rankStopSectionLayerCol
end Q484.Height
