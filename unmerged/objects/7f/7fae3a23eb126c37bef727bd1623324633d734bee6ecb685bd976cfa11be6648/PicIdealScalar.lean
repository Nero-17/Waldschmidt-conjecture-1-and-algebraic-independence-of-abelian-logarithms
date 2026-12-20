import Q484.HeightFull.PicGeoScale
namespace Q484.HeightFull
theorem picIdealScalar {R U V : Type} [CommRing R] [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (F : V →ₗ[R] U →ₗ[R] V) (u : U)
    (norm : ∀ v, F v u = v) (v : V) (l : Rˣ) :
    F v ((l : R) • u) = (l : R) • v := by
  rw [map_smul, norm]
#print axioms picIdealScalar
end Q484.HeightFull
