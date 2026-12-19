import Q484.HeightFull.ActualVectorAtlasRead

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {S X D E : Scheme.{0}} (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)
local notation "p₁" => (𝔸(Unit; U.toScheme) ↘ U.toScheme)
local notation "p₂" => (𝔸(Unit; V.toScheme) ↘ V.toScheme)

theorem sectionCoordinates (d : Γ((I₀).toScheme,⊤)) (π : X ⟶ S)
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback p₁ i U.ι π) (hj : IsPullback p₂ j V.ι π)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (p : D ⟶ U.toScheme) (q : E ⟶ V.toScheme)
    (r : D ⟶ X) (t : E ⟶ X) (hr : p ≫ U.ι = r ≫ π) (ht : q ≫ V.ι = t ≫ π) :
    ∃ (z : Γ(D,⊤)) (w : Γ(E,⊤)),
      ∀ {T : Scheme.{0}} (a : T ⟶ D) (b : T ⟶ E) (x : T ⟶ (I₀).toScheme),
        x ≫ (I₀).ι = (a ≫ p) ≫ U.ι → x ≫ (I₀).ι = (b ≫ q) ≫ V.ι →
        a ≫ r = b ≫ t → b.appTop w = a.appTop z + x.appTop d := by
  obtain ⟨z,hz⟩ := readChart U π i hi p r hr
  obtain ⟨w,hw⟩ := readChart V π j hj q t ht
  refine ⟨z,w,?_⟩
  intro T a b x hp hq hab
  have he : homOfVector (b ≫ q) (fun _ : Unit => b.appTop w) =
      homOfVector (b ≫ q) (fun _ : Unit => a.appTop z + x.appTop d) := by
    apply hj.hom_ext
    · rw [homOfVector_over,homOfVector_over]
    · rw [hw,← changeChart U V d i j glue x _ _ hp hq,hz,hab]
  have e := congrArg (fun g : T ⟶ 𝔸(Unit; V.toScheme) => g.appTop (coord V.toScheme ())) he
  simpa only [homOfVector_appTop_coord] using e

#print axioms sectionCoordinates
end
end Q484.HeightFull.ActualVectorAtlas
