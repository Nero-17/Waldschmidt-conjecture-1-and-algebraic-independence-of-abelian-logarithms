import Q484.CrystalFull.TransportFiniteResidue
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
set_option Elab.async false
theorem transport_full_residue (p : ℕ) [Fact p.Prime] {D : Type} [NormedField D]
    [IsUltrametricDist D] [NormedAlgebra ℚ_[p] D] [FiniteDimensional ℚ_[p] D]
    (H H' : WeierstrassCurve (traceTransportBall D)) [H.IsElliptic] [H'.IsElliptic] :
    let k : Subfield (ResidueField (traceTransportBall D)) := ⊤
    Finite k ∧ CharP k p ∧ Nat.card k = Nat.card (ResidueField (traceTransportBall D)) ∧
      ∃ E E' : WeierstrassCurve k, E.IsElliptic ∧ E'.IsElliptic ∧
        H.map (residue _) = E.map k.subtype ∧ H'.map (residue _) = E'.map k.subtype := by
  intro k
  obtain ⟨fin,cp⟩ := transport_finite_residue p D
  have sur : Function.Surjective k.subtype := fun x => ⟨⟨x,by simp [k]⟩,rfl⟩
  let f := (residue (traceTransportBall D)).codRestrict k (fun x => by simp [k])
  refine ⟨Finite.of_injective _ k.subtype.injective,
    charP_of_injective_ringHom k.subtype.injective p,
    Nat.card_congr (Equiv.ofBijective k.subtype ⟨k.subtype.injective,sur⟩),
    H.map f,H'.map f,inferInstance,inferInstance,?_,?_⟩
  · rw [WeierstrassCurve.map_map]
    rfl
  · rw [WeierstrassCurve.map_map]
    rfl
#print axioms transport_full_residue
end Q484.CrystalFull
