import Q484.HeightFull.SigmaExtensionSection

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height

variable {K L A : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup A]
    {U B H : Over (Spec (.of K))} [GrpObj B] [GrpObj H]
    (f : H ⟶ B) [IsMonHom f] (i : U ⟶ B) [Mono i] (s : U ⟶ H)
    (section_eq : s ≫ f = i)
    (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (bad : Set A) (t : A → schemePoints H (Over.mk (fieldSpecMap K L)))
    (ht : ∀ a ∉ bad, identify (mapFieldPoints f (t a)) = a)
    (lift : ∀ a ∉ bad, ∃ v : Over.mk (fieldSpecMap K L) ⟶ U, (t a).toMul = v ≫ s)

include section_eq ht lift in
theorem h23FrameSection (u : Over.mk (fieldSpecMap K L) ⟶ U)
    (hu : identify (Additive.ofMul (u ≫ i)) ∉ bad) :
    t (identify (Additive.ofMul (u ≫ i))) = Additive.ofMul (u ≫ s) := by
  obtain ⟨v,hv⟩ := lift _ hu
  have h := identify.injective (ht _ hu)
  have eq : v = u := by
    apply (cancel_mono i).mp
    have hp := congrArg Additive.toMul h
    change (t (identify (Additive.ofMul (u ≫ i)))).toMul ≫ f = u ≫ i at hp
    rwa [hv, Category.assoc, section_eq] at hp
  subst v
  exact Additive.toMul.injective hv

include section_eq ht lift in
theorem h23FrameNormal (frame : schemePoints H (Over.mk (fieldSpecMap K L)) → ℂ)
    (norm : ∀ a ∉ bad, frame (t a) = 1)
    (u : Over.mk (fieldSpecMap K L) ⟶ U)
    (hu : identify (Additive.ofMul (u ≫ i)) ∉ bad) :
    frame (Additive.ofMul (u ≫ s)) = 1 := by
  rw [← h23FrameSection f i s section_eq identify bad t ht lift u hu]
  exact norm _ hu

#print axioms h23FrameSection
#print axioms h23FrameNormal
end Q484.Height
