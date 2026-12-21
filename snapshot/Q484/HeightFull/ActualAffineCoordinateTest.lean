import Q484.HeightFull.ActualVectorAtlasGroupDense
import Q484.HeightFull.DescendDense

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [Algebra K ℂ]

theorem complexTestOpen {T : Over (Spec (.of K))} [LocallyOfFiniteType T.hom]
    (h : (Over.mk (fieldSpecMap K ℂ) ⟶ T) → Prop)
    (V : T.left.Opens) (hd : Dense (V : Set T.left))
    (ok : ∀ p, p.left (⊥ : PrimeSpectrum ℂ) ∈ V → h p) : ComplexTest h := by
  apply dense_iff_inter_open.mpr
  intro U hu hn
  obtain ⟨_,⟨hu',hv⟩,p,rfl⟩ := dense_iff_inter_open.mp (descendDense ℂ T) _
    (hu.inter V.isOpen) (dense_iff_inter_open.mp hd U hu hn)
  exact ⟨_,hu',⟨p,ok p hv⟩,rfl⟩

theorem complexTestSmooth {T B : Over (Spec (.of K))} [LocallyOfFiniteType T.hom]
    (π : T ⟶ B) [Smooth π.left] (h : (Over.mk (fieldSpecMap K ℂ) ⟶ T) → Prop)
    (W : B.left.Opens) (hd : Dense (W : Set B.left))
    (ok : ∀ p, π.left (p.left (⊥ : PrimeSpectrum ℂ)) ∈ W → h p) : ComplexTest h := by
  apply complexTestOpen h (π.left ⁻¹ᵁ W) _ ok
  apply dense_iff_inter_open.mpr
  intro U hu hn
  obtain ⟨_,⟨x,hx,rfl⟩,hw⟩ := dense_iff_inter_open.mp hd _
    (π.left.isOpenMap U hu) (hn.image π.left)
  exact ⟨x,hx,hw⟩

#print axioms complexTestOpen
#print axioms complexTestSmooth
end Q484.HeightFull.ActualVectorAtlas
