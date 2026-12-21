import JVNSevenGen

open CategoryTheory AlgebraicGeometry

namespace Q484.Main

theorem jwIntersectionRestriction {X : Scheme} (U V : X.Opens)
    {S : Scheme} (p : X ⟶ S) :
    (X.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ U.ι) ≫ p =
        (U ⊓ V).ι ≫ p ∧
    (X.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ V.ι) ≫ p =
        (U ⊓ V).ι ≫ p ∧
    (X.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ U.ι) ≫ p =
        (X.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ V.ι) ≫ p := by
  have hU : X.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ U.ι = (U ⊓ V).ι := by
    simp
  have hV : X.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ V.ι = (U ⊓ V).ι := by
    simp
  rw [hU, hV]
  exact ⟨rfl, rfl, rfl⟩

theorem jwPreimageStructure {X Y S T : Scheme} (U V : Y.Opens)
    (f : X ⟶ Y) (p : X ⟶ S) (q : Y ⟶ T) (b : S ⟶ T)
    (base : IsPullback f p q b) :
    (X.homOfLE (show (f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V) ≤ f ⁻¹ᵁ U from inf_le_left) ≫
      (f ⁻¹ᵁ U).ι) ≫ p ≫ b =
      ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)).ι ≫ f ≫ q ∧
    (X.homOfLE (show (f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V) ≤ f ⁻¹ᵁ V from inf_le_right) ≫
      (f ⁻¹ᵁ V).ι) ≫ p ≫ b =
      ((f ⁻¹ᵁ U) ⊓ (f ⁻¹ᵁ V)).ι ≫ f ≫ q := by
  have h := jwIntersectionRestriction (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) (p ≫ b)
  rw [base.w]
  exact ⟨h.1, h.2.1⟩

#print axioms jwPreimageStructure
end Q484.Main
