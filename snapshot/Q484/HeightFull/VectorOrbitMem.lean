import Q484.HeightFull.VectorOrbitPoint
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.Height Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj

theorem vectorOrbitMem {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space (Fin 3) K)
    (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ) (surj : Function.Surjective l)
    (ker : ∀ z ∈ L.lattice, l z = 0)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (σ : F →ₐ[K] ℂ)
    {H : Over (Spec (.of K))} [GrpObj H] [IsCommMonObj H]
    (p : H ⟶ A.variety) [IsMonHom p]
    (hp : Function.Injective (mapFieldPoints p :
      schemePoints H (Over.mk (fieldSpecMap K F)) →+ A.pointsOver F))
    (x : schemePoints H (Over.mk (fieldSpecMap K F))) (hx : x ≠ 0) :
    (mapFieldPoints p x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2 := by
  letI : Algebra F ℂ := σ.toRingHom.toAlgebra
  have : Epi (changeArrow σ).left := fieldSpecMap_epi F ℂ
  let y := restrictPoints A.variety (changeArrow σ) (mapFieldPoints p x)
  have hy : y ≠ 0 := (map_ne_zero_iff _ (restrictPoints_injective A.variety
    (changeArrow σ))).mpr ((map_ne_zero_iff _ hp).mpr hx)
  apply (change_mem σ _ (mapFieldPoints p x).toMul).mp
  change y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2
  obtain ⟨z,hz⟩ := surj y
  rw [← hz]
  exact mem z (fun h => hy (hz.symm.trans (ker z h)))

#print axioms vectorOrbitMem
end Q484.HeightFull
