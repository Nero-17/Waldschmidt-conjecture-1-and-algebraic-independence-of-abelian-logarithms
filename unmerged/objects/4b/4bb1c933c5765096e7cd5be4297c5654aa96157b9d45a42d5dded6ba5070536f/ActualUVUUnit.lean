import Q484.HeightFull.ActualVectorAtlasGroupDense
import Q484.HeightFull.ActualVectorAtlasCorrection

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AffineSpace Q484.Geometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [Algebra K ℂ]
set_option quotPrecheck false
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)

theorem unitVUU {X : D₀} {S : Scheme.{0}} {U V : S.Opens}
    (π : X.left ⟶ S) (i : 𝔸(Unit; U.toScheme) ⟶ X.left)
    (j : 𝔸(Unit; V.toScheme) ⟶ X.left)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (e : 𝟙_ D₀ ⟶ X) (m : X ⊗ X ⟶ X)
    (good : (C₀ ⟶ X) → Prop) (dense : ComplexTest good)
    (read : ∀ p : C₀ ⟶ X, good p →
      ∃ (a : (C₀).left ⟶ V.toScheme) (b : (C₀).left ⟶ U.toScheme)
        (u v s t : Γ((C₀).left,⊤)),
        homOfVector a (fun _ : Unit => u) ≫ j = (toUnit C₀ ≫ e).left ∧
        homOfVector a (fun _ : Unit => 0) ≫ j = (toUnit C₀ ≫ e).left ∧
        homOfVector b (fun _ : Unit => v) ≫ i = p.left ∧
        homOfVector b (fun _ : Unit => u + v + s*t) ≫ i =
          (plus m (toUnit C₀ ≫ e) p).left ∧ s = 0) :
    ComplexTest (fun p : C₀ ⟶ X => plus m (toUnit C₀ ≫ e) p = p) := by
  have h (p : C₀ ⟶ X) (hp : good p) : plus m (toUnit C₀ ≫ e) p = p := by
    obtain ⟨a,b,u,v,s,t,hu,hzero,hv,hs,hs₀⟩ := read p hp
    have hu₀ : u = 0 := coord_eq V j π hj a (hu.trans hzero.symm)
    apply Over.OverMorphism.ext
    rw [hu₀,hs₀,zero_mul,zero_add,add_zero] at hs
    exact hs.symm.trans hv
  intro x
  apply closure_mono _ (dense x)
  rintro _ ⟨p,rfl⟩
  exact ⟨⟨p.val,h p.val p.property⟩,rfl⟩
#print axioms unitVUU
end
end Q484.HeightFull.ActualVectorAtlas
