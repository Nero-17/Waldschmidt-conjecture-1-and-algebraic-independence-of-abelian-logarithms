import JPHeightGlue
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.AddChange
universe u v
/-- Q484 lines 912 and 1856, geometric prerequisite for the ample height comparison. -/
theorem JQHeightGlue {X Y S : Scheme.{u}} (𝒰 : Scheme.OpenCover.{v} X)
    (𝒱 : Y.OpenCover) (p : X ⟶ S) (q : Y ⟶ S)
    (f : ∀ i, 𝒰.X i ⟶ Y)
    (hf : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ f i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ f j)
    (hp : ∀ i, f i ≫ q = 𝒰.f i ≫ p)
    (hc : ∀ j, IsClosedImmersion (𝒱.pullbackHom (𝒰.glueMorphisms f hf) j)) :
    ∃! g : X ⟶ Y, IsClosedImmersion g ∧ g ≫ q = p ∧ ∀ i, 𝒰.f i ≫ g = f i := by
  obtain ⟨g, hg, hu⟩ := JPHeightGlue 𝒰 f hf
  have he : 𝒰.glueMorphisms f hf = g := hu _ (fun i => 𝒰.ι_glueMorphisms f hf i)
  rw [he] at hc
  refine ⟨g, ⟨IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) 𝒱 hc, ?_, hg⟩, fun h hh => hu h hh.2.2⟩
  apply 𝒰.hom_ext
  intro i
  rw [← Category.assoc, hg i, hp i]
end Q484.AddChange
