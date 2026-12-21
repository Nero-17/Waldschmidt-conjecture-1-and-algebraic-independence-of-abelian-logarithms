import Q484.SignedFull.DirectPsiManyCoordLong

namespace Q484.CrystalFull
open Q484.Height Q484.HeightFull Q484.Geometry Q484.Crystal
open scoped Classical PeriodPair

theorem descendThreePeriodsN7 {ι F : Type} [Fintype ι] [Field F] [NumberField F]
    (W : ι → WeierstrassCurve F)
    (input : ∀ i (σ : F →+* ℂ), ∃ L, SignedPointPeriod ((W i).map σ) L) :
    ∃ periods : Finset _, ∀ (K : Type) [Field K] [NumberField K] [Algebra F K]
      (i : ι) (φ : K →+* ℂ), ∃ L ∈ periods,
        SignedPointPeriod (((W i).baseChange K).map φ) L := by
  choose L hL using input
  letI := Fintype.ofFinite (F →+* ℂ)
  let family := fun t : ι × (F →+* ℂ) => L t.1 t.2
  refine ⟨Finset.univ.image family, ?_⟩
  intro K _ _ _ i φ
  let σ := φ.comp (algebraMap F K)
  exact ⟨L i σ, Finset.mem_image_of_mem family (Finset.mem_univ (i, σ)), hL i σ⟩

#print axioms descendThreePeriodsN7
end Q484.CrystalFull
