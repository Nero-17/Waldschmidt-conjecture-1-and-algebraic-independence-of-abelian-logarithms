import JActualMilneRankTransport
import JActualMilneTransportInverse
import JActualMilneTransportComplement
import Q484.Geometry.MonHom
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Main
open Q484.Rank

set_option backward.isDefEq.respectTransparency false

theorem actualMilneTransportSections {P Q : AbelianVariety ℚ}
    (s : MilneDegreeSections25 P) (e : P.variety ≅ Q.variety)
    [IsMonHom e.hom] [IsMonHom e.inv] : MilneDegreeSections25 Q where
  complement := actualMilneTransportComplement s e
  inverse := by
    intro W a ha hf hs
    obtain ⟨ht,u,hu,hinv⟩ := actualMilneTransportInverse s e a hf hs
    refine ⟨ht,u,hu,?_⟩
    have hu0 := hinv (pointSupport Q.variety (0 : Q.points).toMul)
    rw [actualMilneRankTransport e a] at hu0
    exact hu0

theorem actualMilneAllPowersOfOne {A P : AbelianVariety ℚ}
    (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety))
    [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π))
    (s : MilneDegreeSections25 P) :
    ∀ (Q : AbelianVariety ℚ)
      (ρ : powerIndex A (AlgebraicClosure ℚ) → (Q.variety ⟶ A.variety)),
      (∀ i, IsMonHom (ρ i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) Q.variety ρ) →
      MilneDegreeSections25 Q := by
  intro Q ρ hom k
  letI : ∀ i, IsMonHom (ρ i) := hom
  obtain ⟨e,hf,hg,_⟩ := actualMilnePowerGroupIso π ρ h k
  exact actualMilneTransportSections s e

end Q484.Main
