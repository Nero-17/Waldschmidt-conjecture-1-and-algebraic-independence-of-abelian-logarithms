import Mathlib

namespace Q484.CrystalFull

/-- Every maximal ideal over I gives a geometric point. Intersecting the
kernels detects the radical, including when the fibre has nilpotents. -/
theorem n23GeometricIdealDetect {k B : Type*} [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [FiniteDimensional k B] (I : Ideal B) :
    ∀ b : B, (∀ P : B →ₐ[k] k, I ≤ RingHom.ker P.toRingHom →
      P b = 0) → ∃ n : ℕ, b ^ n ∈ I := by
  intro b vanishes
  haveI : IsArtinianRing B := isArtinian_of_tower k inferInstance
  change b ∈ I.radical
  rw [I.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro J ⟨hIJ,hJ⟩
  letI : J.IsMaximal := hJ
  letI : Field (B ⧸ J) := Ideal.Quotient.field J
  haveI : Module.Finite k (B ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ k J).toLinearMap
      (Ideal.Quotient.mkₐ_surjective k J)
  let φ : (B ⧸ J) →ₐ[k] k := IsAlgClosed.lift
  let P := φ.comp (Ideal.Quotient.mkₐ k J)
  have kill : I ≤ RingHom.ker P.toRingHom := by
    intro x hx
    change φ (Ideal.Quotient.mk J x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hx),map_zero]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply φ.injective
  exact (vanishes P kill).trans (map_zero φ).symm

#print axioms n23GeometricIdealDetect
end Q484.CrystalFull
