import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Q484.HeightFull.ActionRankDomain
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
theorem actionRankSigmaFinite {K : Type} [Field K] (I : Type) [Finite I]
    (C : AbelianVariety K) {J : Type} [Finite J]
    (U : J → (∏ᶜ fun _ : I => C.variety).left.Opens) :
    let f := Sigma.desc (fun i => (U i).ι) ≫ (∏ᶜ fun _ : I => C.variety).hom
    QuasiCompact f ∧ LocallyOfFinitePresentation f ∧ QuasiSeparated f := by
  intro f
  let V := fun j => (U j).toScheme
  have h (j : J) := actionRankDomain I C (U j)
  have hcompact (j : J) : CompactSpace (V j) := by
    have := (h j).1
    exact QuasiCompact.compactSpace_of_compactSpace ((U j).ι ≫ (∏ᶜ fun _ : I => C.variety).hom)
  have : CompactSpace (∐ V : Scheme) := (AlgebraicGeometry.sigmaMk V).compactSpace
  letI : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)
  have hft : LocallyOfFiniteType f := by
    rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType.{0}) (f := f) (AlgebraicGeometry.sigmaOpenCover V)]
    intro j
    change LocallyOfFiniteType (Sigma.ι V j ≫ Sigma.desc (fun i => (U i).ι) ≫ (∏ᶜ fun _ : I => C.variety).hom)
    rw [Sigma.ι_comp_desc_assoc]
    exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mp (h j).2.1
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact ⟨inferInstance, LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hft, inferInstance⟩
#print axioms actionRankSigmaFinite
end Q484.HeightFull




