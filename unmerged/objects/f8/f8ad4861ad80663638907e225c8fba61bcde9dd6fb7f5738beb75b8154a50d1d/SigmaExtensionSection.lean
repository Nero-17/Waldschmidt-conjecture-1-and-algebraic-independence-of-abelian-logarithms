import Q484.Geometry.Galois
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height.SigmaExtension
variable {K L A : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup A]
    {U B H : Over (Spec (.of K))} [GrpObj B] [GrpObj H]
    (f : H ⟶ B) [IsMonHom f] (i : U ⟶ B) (s : U ⟶ H) (section_eq : s ≫ f = i)
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (rC : schemePoints H (Over.mk (fieldSpecMap K L)) → ℂ)
    (norm : ∀ u : Over.mk (fieldSpecMap K L) ⟶ U, rC (Additive.ofMul (u ≫ s)) = 1)
    (bad : Set A)
    (cover : ∀ a ∉ bad, ∃ u : Over.mk (fieldSpecMap K L) ⟶ U,
      identify (Additive.ofMul (u ≫ i)) = a)

include section_eq norm cover in
theorem line_section_chart (σ : L ≃ₐ[K] L) (a : A) (ha : a ∉ bad) :
    ∃ z, identify (mapFieldPoints f z) = a ∧ rC z = 1 ∧ rC (σ • z) = 1 := by
  obtain ⟨u,hu⟩ := cover a ha
  refine ⟨Additive.ofMul (u ≫ s), ?_, norm u, ?_⟩
  · change identify (Additive.ofMul ((u ≫ s) ≫ f)) = a
    rw [Category.assoc, section_eq, hu]
  · change rC (Additive.ofMul (galoisArrow σ ≫ u ≫ s)) = 1
    rw [← Category.assoc]
    exact norm _

include section_eq norm cover in
theorem line_section_one (a : A) (ha : a ∉ bad) :
    ∃ z, identify (mapFieldPoints f z) = a ∧ rC z = 1 := by
  obtain ⟨z,hz,h,_⟩ := line_section_chart f i s section_eq identify rC norm bad cover 1 a ha
  exact ⟨z,hz,h⟩

end Q484.Height.SigmaExtension
