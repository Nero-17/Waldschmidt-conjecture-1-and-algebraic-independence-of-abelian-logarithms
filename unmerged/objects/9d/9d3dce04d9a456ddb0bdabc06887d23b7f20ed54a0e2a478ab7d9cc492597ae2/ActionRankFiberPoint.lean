import Q484.HeightFull.GoodOpenCoherence
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
theorem actionRankFiberPoint {R : Type} [CommRing R] [IsDomain R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (Y : Over (Spec (.of R))) (y : Y.left) (h : Y.hom y = (⊥ : PrimeSpectrum R)) :
    y ∈ Set.range (pullback.fst Y.hom (goodOpenSpec R K)) := by
  have he : Y.hom y = goodOpenSpec R K (⊥ : PrimeSpectrum K) := by
    rw [h]
    symm
    apply PrimeSpectrum.ext
    change RingHom.ker (algebraMap R K) = ⊥
    exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)
  obtain ⟨p,hp,_⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := Y.hom) (g := goodOpenSpec R K) y (⊥ : PrimeSpectrum K) he
  exact ⟨p,hp⟩
#print axioms actionRankFiberPoint
end Q484.HeightFull
