import Mathlib.AlgebraicGeometry.Gluing
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.AddChange
universe u v

theorem JPHeightGlue {X Y : Scheme.{u}} (𝒰 : Scheme.OpenCover.{v} X)
    (f : ∀ i, 𝒰.X i ⟶ Y)
    (hf : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ f i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ f j) :
    ∃! g : X ⟶ Y, ∀ i, 𝒰.f i ≫ g = f i := by
  refine ⟨𝒰.glueMorphisms f hf, fun i => 𝒰.ι_glueMorphisms f hf i, ?_⟩
  intro g hg
  exact 𝒰.hom_ext g _ (fun i => (hg i).trans (𝒰.ι_glueMorphisms f hf i).symm)
end Q484.AddChange
