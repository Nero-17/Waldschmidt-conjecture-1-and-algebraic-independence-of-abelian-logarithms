import Q484.HeightFull.ActionGeometricLine
import Q484.HeightFull.ActionLocalSections
import Q484.HeightFull.MarkedUnitOrbitNatural
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height
open Q484.Height.IntegralTorus Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1200000

theorem rankArchJointTor {K : Type} [Field K] [Algebra K ℂ]
    {C : AbelianVariety K} {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
    {π : T ⟶ C.variety} [IsMonHom π] {inc : schemeTorus K Unit ⟶ T}
    {e : C.variety.left ⟶ space (Fin 3) K} {r : C.pointsOver ℂ}
    (geom : ActionCartierCharts π inc e r) :
    Function.Surjective (markedGroundMap π) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,i,hi,complement,charts,_⟩ := geom
  intro a
  obtain ⟨U,hu,s,hs⟩ := action_local_sections π i complement charts
    (a.toMul.left (⊥ : PrimeSpectrum K))
  have hr : Set.range a.toMul.left ⊆ Set.range U.ι := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum K) x ⊥]
    exact ⟨⟨_,hu⟩,rfl⟩
  let v := IsOpenImmersion.lift U.ι a.toMul.left hr
  have hv : v ≫ U.ι = a.toMul.left := IsOpenImmersion.lift_fac _ _ _
  have he : (v ≫ s) ≫ π.left = a.toMul.left := by rw [Category.assoc,hs,hv]
  have hw : (v ≫ s) ≫ T.hom = 𝟙 (Spec (.of K)) := by
    rw [← Over.w π,← Category.assoc,he]
    exact Over.w a.toMul
  refine ⟨Additive.ofMul (Over.homMk (v ≫ s) hw),?_⟩
  apply Additive.toMul.injective
  exact Over.OverMorphism.ext he

#print axioms rankArchJointTor
end Q484.HeightFull
