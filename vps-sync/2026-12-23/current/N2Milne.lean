import JActualMilneDegreeFromReferences
import JActualMilneTransportSections
import JMilne2Power

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Main
open Q484.Rank
set_option backward.isDefEq.respectTransparency false

theorem n2_specified_milne {A P : AbelianVariety ℚ}
    (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety))
    [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π))
    (ref : MilneSections25 P)
    (Q : AbelianVariety ℚ)
    (ρ : powerIndex A (AlgebraicClosure ℚ) → (Q.variety ⟶ A.variety))
    [∀ i, IsMonHom (ρ i)]
    (k : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) Q.variety ρ)) :
    MilneDegreeSections25 Q ∧ d11MilneIsogeny24 Q ∧
    (∀ (x y : Q.pointsOver (AlgebraicClosure ℚ)) i,
       Additive.ofMul ((x + y).toMul ≫ ρ i) =
       Additive.ofMul (x.toMul ≫ ρ i) + Additive.ofMul (y.toMul ≫ ρ i)) ∧
    ∃ e : P.variety ≅ Q.variety, IsMonHom e.hom ∧ IsMonHom e.inv ∧
      (∀ i, e.hom ≫ ρ i = π i) ∧ (∀ i, e.inv ≫ π i = ρ i) := by
  obtain ⟨e,hf,hg,hπ,hρ,_⟩ := actualMilnePowerGroupIso π ρ h k
  have s := actualMilneTransportSections
    (P := P) (Q := Q) (actualMilneDegreeFromReferences P ref.complement ref.inverse) e
  refine ⟨s,actualMilneDegreeAddition Q s,?_,e,hf,hg,hπ,hρ⟩
  intro x y i
  exact congrFun (map_add (milnePowerPoints ρ k (AlgebraicClosure ℚ)) x y) i
end Q484.Main
