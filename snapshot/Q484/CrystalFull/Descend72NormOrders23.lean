import Q484.CrystalFull.Descend72NormRam23
import Q484.CrystalFull.Descend72NormOrder23

namespace Q484.CrystalFull
open IsLocalRing IsDiscreteValuationRing

/-- Both reciprocal orders on one branch, with no ramification or rank input. -/
theorem descend72NormOrders23 {R S I : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra R S] [Module.Finite R S] [Module.Free R S]
    [IsLocalHom (algebraMap R S)] [Fintype I]
    (e : ResidueField R ≃ₗ[ResidueField R] ResidueField S)
    {π : R} (hπ : Irreducible π) {t : S} (ht : Irreducible t)
    (X Y Z r s : S) (hr : r ≠ 0) (hs : s ≠ 0)
    (xr : Z = X * r) (ys : Z = Y * s)
    (lr : Module.length S (S ⧸ Ideal.span {r}) = 2)
    (ls : Module.length S (S ⧸ Ideal.span {s}) = 3)
    (a b c : I → Rˣ) :
    let A := Algebra.norm R X * ∏ i, (a i : R)
    let B := Algebra.norm R Y * ∏ i, (b i : R)
    let C := Algebra.norm R Z * ∏ i, (c i : R)
    addVal R C = addVal R A + 2 ∧ addVal R C = addVal R B + 3 := by
  obtain ⟨u, ram⟩ := descend72NormRam23 e hπ ht
  have pos : 0 < Module.finrank R S := Module.finrank_pos
  exact descend72NormReciprocal23 hπ ht pos u ram X Y Z r s hr hs xr ys lr ls a b c

#print axioms descend72NormOrders23
end Q484.CrystalFull
