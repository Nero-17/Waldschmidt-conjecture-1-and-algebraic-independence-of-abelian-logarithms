import Q484.CrystalFull.TransportLiftIntegralPair
import Q484.CrystalFull.TransportUnramifiedPick
namespace Q484.Crystal
open IsLocalRing

theorem transport_pair_residue {O K : Type} [CommRing O] [IsLocalRing O]
    [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (α : O →+* traceTransportBall K) [IsLocalHom α]
    (k : Subfield (ResidueField (traceTransportBall K))) :
    let S := transportPreimage ((ResidueField.map α).comp (residue O)) k
    let ρ := transportPreimageMap ((ResidueField.map α).comp (residue O)) k
    ∀ (D : WeierstrassCurve (ResidueField O)) (X X' : WeierstrassCurve S),
      (X.map S.subtype).map (residue O) = D →
      (X'.map S.subtype).map (residue O) = D →
      X'.map ρ = X.map ρ ∧ (X.map ρ).map k.subtype = D.map (ResidueField.map α) := by
  intro S ρ D X X' hx hx'
  have aux (A : WeierstrassCurve S) (ha : (A.map S.subtype).map (residue O) = D) :
      (A.map ρ).map k.subtype = D.map (ResidueField.map α) := by
    rw [← ha,WeierstrassCurve.map_map,WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    rfl
  refine ⟨?_,aux X hx⟩
  have h := (aux X' hx').trans (aux X hx).symm
  rw [WeierstrassCurve.ext_iff] at h ⊢
  exact ⟨k.subtype.injective h.1,k.subtype.injective h.2.1,k.subtype.injective h.2.2.1,
    k.subtype.injective h.2.2.2.1,k.subtype.injective h.2.2.2.2⟩

theorem transport_pair_char {K : Type} [NormedField K] [IsUltrametricDist K]
    {L : Type} [Field L] {p : ℕ} [CharP L p]
    (α : L →+* ResidueField (traceTransportBall K))
    (k : Subfield (ResidueField (traceTransportBall K))) : CharP k p := by
  constructor
  intro n
  rw [← k.subtype.injective.eq_iff,map_zero,map_natCast,← map_natCast α,← map_zero α,
    α.injective.eq_iff,CharP.cast_eq_zero_iff L p]
#print axioms transport_pair_residue
#print axioms transport_pair_char
end Q484.Crystal
