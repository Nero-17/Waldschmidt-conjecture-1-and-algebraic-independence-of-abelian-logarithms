import Q484.CrystalFull.TransportTorsorArmBase24
namespace Q484.CrystalFull
universe u
theorem torsorConstantsWide24 {S k R A B U : Type u}
    [CommRing S] [CommRing k] [CommRing R] [CommRing A] [CommRing B] [CommRing U]
    [Algebra k A] [Algebra A B] [Algebra R U]
    (I : Ideal R) (δ : S →+* k) (sur : Function.Surjective δ) (ρ : S →+* R)
    (ε : k →+* R ⧸ I) (compat : ∀ z, ε (δ z) = Ideal.Quotient.mk I (ρ z))
    (g : B →+* U ⧸ I.map (algebraMap R U))
    (h : ∀ z, g (algebraMap A B (algebraMap k A (δ z))) =
      Ideal.Quotient.mk _ (algebraMap R U (ρ z))) :
    ∀ z r, ε z = Ideal.Quotient.mk I r →
      g (algebraMap A B (algebraMap k A z)) = Ideal.Quotient.mk _ (algebraMap R U r) := by
  intro z r e
  obtain ⟨s,rfl⟩ := sur z
  rw [h]
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub]
  exact Ideal.mem_map_of_mem (algebraMap R U) (Ideal.Quotient.eq.mp ((compat s).symm.trans e))
#print axioms torsorConstantsWide24
end Q484.CrystalFull
