import Q484.CrystalFull.TransportMixedDifferential

namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
variable {R U B S : Type*} [CommRing R] [CommRing U] [CommRing B] [CommRing S]
    [Algebra R U] [Algebra R B] [Algebra U S] {N : ℕ}
set_option maxHeartbeats 1800000

theorem transportMixedPullExists {C : Type*} [CommRing C] [Algebra R C]
    (d : Derivation R C C) (f : B →ₐ[R] C) :
    ∃ F : Ω[B⁄R] →ₗ[R] C, ∀ x y : B, F (x • D R B y) = f x * d (f y) := by
  letI : Algebra B C := f.toRingHom.toAlgebra
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let δ : Derivation R B C := Derivation.mk' (d.toLinearMap.comp f.toLinearMap) (by
    intro x y
    rw [Algebra.smul_def, Algebra.smul_def]
    change d (f (x*y)) = f x * d (f y) + f y * d (f x)
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul])
  refine ⟨δ.liftKaehlerDifferential.restrictScalars R, fun x y => ?_⟩
  rw [LinearMap.restrictScalars_apply, map_smul, δ.liftKaehlerDifferential_comp_D,
    Algebra.smul_def]
  rfl

theorem transportMixedPull [Algebra R S] [IsScalarTower R U S]
    (pos : 0 < N) (hs : (N : U) = 0)
    (path : B →ₐ[R] AdjoinRoot (X^N : U[X]))
    (φ : AdjoinRoot (X^N : U[X]) →ₐ[U] S) (δ : Derivation U S S)
    (repr : S →ₗ[U] (ℕ →₀ U)) (hroot : δ (φ (AdjoinRoot.root _)) = 1)
    (hshift : ∀ x, pdDiff (repr x) = repr (δ x))
    (hconst : ∀ F : U[X], repr (φ (AdjoinRoot.mk (X^N : U[X]) F)) 0 = F.coeff 0)
    (ω : Ω[B⁄R]) :
    repr ((transportMixedPullExists (δ.restrictScalars R)
      ((φ.restrictScalars R).comp path)).choose ω) =
      PDSeries.truncEmbed pos hs (traceTruncForm hs path ω) := by
  exact transportMixedDifferential pos hs path φ δ repr hroot hshift hconst _
    (transportMixedPullExists (δ.restrictScalars R)
      ((φ.restrictScalars R).comp path)).choose_spec ω

#print axioms transportMixedPull
end Q484.CrystalFull
