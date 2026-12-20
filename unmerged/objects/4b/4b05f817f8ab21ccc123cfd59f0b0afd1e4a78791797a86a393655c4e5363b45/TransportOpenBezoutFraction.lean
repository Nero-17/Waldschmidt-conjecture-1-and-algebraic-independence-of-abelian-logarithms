import Q484.CrystalFull.TransportReferencePreimage
namespace Q484.Crystal
universe u
variable {O G : Type u} [CommRing O] [IsDomain O] [Field G]
variable (F : Type u) [Field F] [Algebra O F] [IsFractionRing O F]

theorem transport_preimage_fraction (ρ : O →+* G) (k : Subfield G)
    (p : O) (hp : p ≠ 0) (hz : ρ p = 0) : IsFractionRing (transportPreimage ρ k) F := by
  let A := transportPreimage ρ k
  have hi := IsFractionRing.injective O F
  letI : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr
    (fun _ _ h => Subtype.ext (hi h))
  refine IsFractionRing.of_field A F fun z => ?_
  obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective O z
  have mem (x : O) : x*p ∈ A := by
    change ρ (x*p) ∈ k
    rw [map_mul,hz,mul_zero]
    exact k.zero_mem
  refine ⟨⟨a*p,mem a⟩,⟨b*p,mem b⟩,?_⟩
  change z = algebraMap O F (a*p) / algebraMap O F (b*p)
  rw [map_mul,map_mul,mul_div_mul_right _ _ ((map_ne_zero_iff _ hi).mpr hp)]
  exact he.symm

theorem transport_preimage_fraction_prime [CharZero O] (ρ : O →+* G) (k : Subfield G)
    (p : ℕ) [Fact p.Prime] [CharP G p] : IsFractionRing (transportPreimage ρ k) F := by
  exact transport_preimage_fraction F ρ k (p:O)
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (by rw [map_natCast,CharP.cast_eq_zero])
#print axioms transport_preimage_fraction_prime
end Q484.Crystal

