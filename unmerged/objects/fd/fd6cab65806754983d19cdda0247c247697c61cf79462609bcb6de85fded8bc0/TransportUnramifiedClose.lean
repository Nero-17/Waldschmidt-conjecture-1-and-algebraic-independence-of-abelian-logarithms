import Q484.CrystalFull.TransportReferencePreimageMap
import Q484.CrystalFull.JetModelBall
import Q484.CrystalFull.TransportVerticalUniversal
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull
theorem transport_unramified_close {K O R : Type} [NormedField K] [IsUltrametricDist K]
    [CommRing O] [IsLocalRing O] [CommRing R]
    (α : O →+* traceTransportBall K) [IsLocalHom α]
    (k : Subfield (ResidueField (traceTransportBall K)))
    (γ : R →+* k) (β : R →+* traceTransportBall K)
    (red : ∀ z, k.subtype (γ z) = residue (traceTransportBall K) (β z)) :
    let S := transportPreimage ((ResidueField.map α).comp (residue O)) k
    let ρ := transportPreimageMap ((ResidueField.map α).comp (residue O)) k
    ∀ (x : S) (y : R), ρ x = γ y → ‖((α.comp S.subtype) x : K) - (β y : K)‖ < 1 := by
  intro S ρ x y eq
  apply (jetModelBall_residue_eq_iff _ _).mp
  exact (ResidueField.map_residue α x.val).symm.trans ((congrArg k.subtype eq).trans (red y))
#print axioms transport_unramified_close
end Q484.Crystal
