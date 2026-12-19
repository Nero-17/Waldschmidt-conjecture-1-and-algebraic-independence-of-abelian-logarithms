import Q484.HeightFull.DescendPatchSection

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull

theorem descendSectionPullback {X Y X' Y' : Scheme.{0}}
    {a : X' ⟶ X} {π' : X' ⟶ Y'} {π : X ⟶ Y} {b : Y' ⟶ Y}
    (square : IsPullback a π' π b) (V : Y.Opens)
    (s : V.toScheme ⟶ X) (h : s ≫ π = V.ι) :
    ∃ s' : (b ⁻¹ᵁ V).toScheme ⟶ X', s' ≫ π' = (b ⁻¹ᵁ V).ι := by
  have eq : ((b ∣_ V) ≫ s) ≫ π = (b ⁻¹ᵁ V).ι ≫ b := by
    rw [Category.assoc, h, morphismRestrict_ι]
  exact ⟨square.lift _ _ eq, square.lift_snd _ _ eq⟩

#print axioms descendSectionPullback
end Q484.HeightFull
