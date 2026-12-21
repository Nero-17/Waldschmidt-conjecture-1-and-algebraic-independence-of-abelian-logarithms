import Q484.Unnumbered.OmegaRepN6
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 1000000

theorem translation_generic_point (E : AbelianVariety ℚ)
    [IsIntegral (powerBaseObject E).variety.left]
    {F : Type} [Field F] [Algebra Ω F]
    (y : (powerBaseObject E).pointsOver F)
    (hy : y.toMul.left (⊥ : PrimeSpectrum F) = genericPoint (powerBaseObject E).variety.left)
    (x : (powerBaseObject E).points) :
    (y.toMul ≫ pointTranslation x).left (⊥ : PrimeSpectrum F) =
      genericPoint (powerBaseObject E).variety.left := by
  let A := powerBaseObject E
  let z := y - A.extend F x
  have hz : z.toMul ≫ pointTranslation x = y.toMul := by
    let s : A.variety ⟶ fieldSource Ω := Over.homMk A.variety.hom (Category.comp_id _)
    have hs : z.toMul ≫ s = fieldPointArrow Ω F := Over.OverMorphism.ext (Over.w z.toMul)
    change z.toMul ≫ ((s ≫ x.toMul) * 𝟙 _) = y.toMul
    rw [MonObj.comp_mul, ← Category.assoc, hs, Category.comp_id]
    exact congrArg Additive.toMul (show A.extend F x + z = y by unfold z; abel)
  have hc : closure ({genericPoint A.variety.left} : Set A.variety.left) = Set.univ :=
    (IrreducibleSpace.isIrreducible_univ A.variety.left).closure_genericPoint isClosed_univ
  have hg (a : A.variety.left) : genericPoint A.variety.left ⤳ a :=
    specializes_iff_mem_closure.mpr (by rw [hc]; trivial)
  apply Inseparable.eq
  apply Specializes.antisymm
  · have h := (hg (z.toMul.left (⊥ : PrimeSpectrum F))).map (pointTranslation x).left.continuous
    change (pointTranslation x).left (genericPoint A.variety.left) ⤳
      (z.toMul ≫ pointTranslation x).left (⊥ : PrimeSpectrum F) at h
    rw [hz, hy] at h
    change (pointTranslation x).left (y.toMul.left (⊥ : PrimeSpectrum F)) ⤳ _
    rw [hy]
    exact h
  · exact hg _

#print axioms translation_generic_point
end Q484.Unnumbered
