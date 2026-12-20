import Q484.HeightFull.VectorOpenSquare
import Q484.Projection.Integral
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] (A : AbelianVariety K) (W : A.variety.left.Opens)
local notation "W₀" => vectorOpen A W


theorem vectorOpenDomain (hw : Nonempty W) : IsDomain Γ((vectorOpen A W).left,⊤) := by
  haveI := Q484.Projection.abelian_integral A
  haveI : Nonempty W := hw
  exact Function.Injective.isDomain W.topIso.hom.hom
    (ConcreteCategory.bijective_of_isIso W.topIso.hom).injective

theorem vectorOpenField (hw : Nonempty W) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (j : Γ((vectorOpen A W).left,⊤) →+* F),
      Function.Injective j ∧ ∀ k : K, j (baseConstant W₀ k) = algebraMap K F k := by
  letI := vectorOpenDomain A W hw
  let F := FractionRing Γ((vectorOpen A W).left,⊤)
  let j := algebraMap Γ((vectorOpen A W).left,⊤) F
  let c : K →+* Γ((vectorOpen A W).left,⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ (W₀).hom.appTop).hom
  letI := (j.comp c).toAlgebra
  exact ⟨F,inferInstance,inferInstance,j,IsFractionRing.injective Γ((vectorOpen A W).left,⊤) F,fun _ => rfl⟩

#print axioms vectorOpenField
end Q484.HeightFull

