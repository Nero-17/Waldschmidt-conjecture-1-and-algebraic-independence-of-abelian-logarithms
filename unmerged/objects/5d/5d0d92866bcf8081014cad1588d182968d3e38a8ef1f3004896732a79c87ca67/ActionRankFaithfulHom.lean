import Mathlib

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.HeightFull

theorem actionRankFaithfulHom {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {X Y : C} [MonObj X] [MonObj Y] (f : X ⟶ Y) [IsMonHom (F.map f)]
    (h₀ : Function.Injective (fun a : 𝟙_ C ⟶ Y => F.map a))
    (h₂ : Function.Injective (fun a : X ⊗ X ⟶ Y => F.map a)) : IsMonHom f := by
  constructor
  · apply h₀
    dsimp only
    apply (cancel_epi (ε F)).mp
    rw [F.map_comp, ← Category.assoc]
    exact IsMonHom.one_hom (F.map f)
  · apply h₂
    dsimp only
    apply (cancel_epi (Functor.LaxMonoidal.μ F X X)).mp
    rw [F.map_comp, F.map_comp, ← Category.assoc, ← Category.assoc,
      ← μ_natural, Category.assoc (F.map f ⊗ₘ F.map f)]
    exact IsMonHom.mul_hom (F.map f)

#print axioms actionRankFaithfulHom
end Q484.HeightFull



