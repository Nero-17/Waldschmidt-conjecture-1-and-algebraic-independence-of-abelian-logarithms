import Q484.HeightFull.GoodOpenSquareCompare
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout IntegralTorus

theorem goodOpenFixed_comm {K R O H : Type} [Field K] [NumberField K] [CommRing R]
    [CommRing O] [Field H] [Algebra (𝓞 K) R] (s : 𝓞 K) [IsLocalization.Away s R]
    [Algebra R K] [Algebra K H] [Algebra O H]
    (hu : ∀ x : 𝓞 K, algebraMap R K (algebraMap (𝓞 K) R x) = (x : K))
    (b : R →+* O)
    (hb : ∀ x : 𝓞 K, algebraMap O H (b (algebraMap (𝓞 K) R x)) = algebraMap K H x) :
    ∀ r : R, algebraMap K H (algebraMap R K r) = algebraMap O H (b r) := by
  have hh : (algebraMap K H).comp (algebraMap R K) = (algebraMap O H).comp b := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, hu, hb]
  exact DFunLike.congr_fun hh

end Q484.Height
