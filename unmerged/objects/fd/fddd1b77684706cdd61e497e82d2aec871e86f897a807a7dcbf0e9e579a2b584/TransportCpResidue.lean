import Q484.CrystalFull.TransportIntrinsicField
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
variable {D K : Type} [NormedField D] [IsUltrametricDist D]
    [NormedField K] [IsUltrametricDist K]
set_option maxHeartbeats 2200000
set_option Elab.async false
theorem transport_cp_residue (p : ℕ) (i : D →+* K) (hi : Isometry i)
    (H : WeierstrassCurve (traceTransportBall D)) [H.IsElliptic]
    [Finite (ResidueField (traceTransportBall D))]
    [CharP (ResidueField (traceTransportBall D)) p] :
    ∃ k : Subfield (ResidueField (traceTransportBall K)), Finite k ∧ CharP k p ∧
      Nat.card (ResidueField (traceTransportBall D)) = Nat.card k ∧
      ∃ E : WeierstrassCurve k, E.IsElliptic ∧
        (H.map (transportBallEmbedding i hi)).map (residue _) = E.map k.subtype := by
  let j := transportBallEmbedding i hi
  letI : IsLocalHom j := by
    constructor
    intro x hx
    apply (jetModelBall_isUnit_iff x).mpr
    have h : ‖i x‖ = 1 := (jetModelBall_isUnit_iff _).mp hx
    rwa [← dist_zero_right, ← map_zero i, hi.dist_eq, dist_zero_right] at h
  let φ := ResidueField.map j
  let E := (H.map (residue _)).map φ.rangeRestrictField
  refine ⟨φ.fieldRange,Finite.of_surjective _ φ.rangeRestrictField_bijective.2,
    charP_of_injective_ringHom φ.rangeRestrictField.injective p,
    Nat.card_congr (Equiv.ofBijective _ φ.rangeRestrictField_bijective),
    E,by unfold E; infer_instance,?_⟩
  have he : (residue (traceTransportBall K)).comp j =
      (φ.fieldRange.subtype.comp φ.rangeRestrictField).comp (residue (traceTransportBall D)) :=
    RingHom.ext fun x => (ResidueField.map_residue j x).symm
  change (H.map j).map (residue _) = ((H.map (residue _)).map φ.rangeRestrictField).map φ.fieldRange.subtype
  rw [WeierstrassCurve.map_map, he, ← WeierstrassCurve.map_map, ← WeierstrassCurve.map_map]
#print axioms transport_cp_residue
end Q484.CrystalFull
