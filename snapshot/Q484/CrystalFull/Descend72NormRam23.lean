import Mathlib

namespace Q484.CrystalFull
open IsLocalRing IsDiscreteValuationRing
open scoped TensorProduct

theorem descend72NormRam23 {R S : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S]
    [IsDiscreteValuationRing S] [Algebra R S] [Module.Finite R S] [Module.Free R S]
    [IsLocalHom (algebraMap R S)]
    (e : ResidueField R ≃ₗ[ResidueField R] ResidueField S)
    {π : R} (hπ : Irreducible π) {t : S} (ht : Irreducible t) :
    ∃ u : Sˣ, algebraMap R S π = ↑u * t ^ Module.finrank R S := by
  have hr : Module.length (ResidueField R) (ResidueField S) = 1 := by
    rw [← e.length_eq, Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]
  have h := length_restrictScalars R S (S ⊗[R] ResidueField R)
  rw [hr, mul_one, length_baseChange, Module.length_eq_of_surjective
    (M := ResidueField R) (residue_surjective (R := R)),
    Module.length_eq_finrank, Module.finrank_self, Nat.cast_one, one_mul] at h
  have hf : Module.length R (S ⊗[R] ResidueField R) = Module.finrank R S := by
    rw [(TensorProduct.comm R S (ResidueField R)).length_eq,
      Module.length_eq_of_surjective (M := ResidueField R ⊗[R] S)
        (residue_surjective (R := R)), Module.length_eq_finrank,
      Module.finrank_baseChange]
  have hn : algebraMap R S π ≠ 0 := fun hz =>
    hπ.ne_zero ((FaithfulSMul.algebraMap_injective R S) (hz.trans (map_zero _).symm))
  obtain ⟨n, u, hu⟩ := eq_unit_mul_pow_irreducible hn ht
  rw [hf, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, hu,
    Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
    ← ht.maximalIdeal_eq, length_quotient_pow_maximalIdeal] at h
  exact ⟨u, by rwa [ENat.natCast_inj.mp h]⟩

#print axioms descend72NormRam23
end Q484.CrystalFull
