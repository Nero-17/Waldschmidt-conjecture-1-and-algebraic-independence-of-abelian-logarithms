import Q484.HeightFull.DescendSectionCoverEnd
import Q484.HeightFull.DescendSectionInitial
import Q484.HeightFull.DescendSectionGeometry
import Q484.HeightFull.DescendSectionEnd
import Q484.HeightFull.N6Spread
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

def n6StageSections {S T U : Scheme.{0}} {I : Type} [Finite I] {X : Over T} {Y : Over S}
    (β : T ⟶ S) (π : X ⟶ Over.mk (pullback.fst β (∏ᶜ fun _ : I => Y).hom))
    {n : ℕ} (V : Fin n → (∏ᶜ fun _ : I => Y).left.Opens)
    (lift : ∀ j, (pullback.snd β (∏ᶜ fun _ : I => Y).hom ⁻¹ᵁ V j).toScheme ⟶ X.left)
    (hsec : ∀ j, lift j ≫ π.left = (pullback.snd β (∏ᶜ fun _ : I => Y).hom ⁻¹ᵁ V j).ι)
    [QuasiCompact π.left] [LocallyOfFiniteType π.left] [Flat π.left] [IsSeparated π.left]
    (u : U ⟶ T) (v : U ⟶ S) (hβ : u ≫ β = v) :=
  let Z := ∏ᶜ fun _ : I => Y
  let Y₀ := (Over.pullback β).obj Y
  let p := π ≫ (descendPowerStage β I Y).inv
  let s := (descendPowerStage β I Y).hom.left ≫ pullback.snd β Z.hom
  have hs : s ≫ Z.hom = (∏ᶜ fun _ : I => Y₀).hom ≫ β := by
    unfold s
    rw [Category.assoc, ← pullback.condition, ← Category.assoc]
    exact congrArg (fun t => t ≫ β) (Over.w (descendPowerStage β I Y).hom)
  have sec := descendSectionInitial (I := I) (Y := Y) β π V lift hsec
  And.intro (descendSectionCoverEnd (I := I) u Y₀ Z s _ _ hs hβ)
    (And.intro (descendSectionGeometry (I := I) (Y := Y) β π u)
      (descendSectionEnd (I := I) (Y := Y₀) u p s V sec.choose sec.choose_spec))

#print axioms n6StageSections
end Q484.HeightFull

