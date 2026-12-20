import Q484.HeightFull.ActualBostTransferNonSplit

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]

theorem actualBostSectionExtend {M : Type} [Field M] [Algebra K M] (i : L →ₐ[K] M)
    (h : actualBostSection E L) : actualBostSection E M := by
  obtain ⟨s,hs⟩ := h
  let z := Spec.map (CommRingCat.ofHom i.toRingHom)
  have hz : z ≫ fieldSpecMap K L = fieldSpecMap K M := by
    change Spec.map (CommRingCat.ofHom i.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)) =
        Spec.map (CommRingCat.ofHom (algebraMap K M))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact i.commutes x
  let x := actualArrowFirst M A.variety
  let y := actualArrowSecond M A.variety
  have hw : x.left ≫ A.variety.hom = (y.left ≫ z) ≫ fieldSpecMap K L := by
    rw [Category.assoc, hz, Over.w x]
    exact (Over.w y).symm
  let a : actualArrowTest M A.variety ⟶ actualArrowTest L A.variety :=
    Over.homMk (pullback.lift x.left (y.left ≫ z) hw) (by
      change pullback.lift x.left (y.left ≫ z) hw ≫
        pullback.fst A.variety.hom (fieldSpecMap K L) ≫ A.variety.hom = _
      rw [pullback.lift_fst_assoc, Over.w x])
  refine ⟨a ≫ s, ?_⟩
  rw [Category.assoc, hs]
  exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)

theorem actualBostSectionComplex [Algebra K ℂ] [Algebra.IsAlgebraic K L]
    (h : actualBostSection E L) : actualBostSection E ℂ :=
  actualBostSectionExtend E L (IsAlgClosed.lift : L →ₐ[K] ℂ) h

theorem actualBostTransferComplex [CharZero K] [Algebra K ℂ] [IsAlgClosed L]
    [Algebra.IsAlgebraic K L] (compare : actualBostLineComparison E L)
    (ns : ¬ actualBostSection E ℂ) : E.universal ∧ E.degree = 1 :=
  actualBostTransferNonSplit E L compare (fun h => ns (actualBostSectionComplex E L h))

#print axioms actualBostSectionExtend
#print axioms actualBostSectionComplex
#print axioms actualBostTransferComplex
end Q484.HeightFull
