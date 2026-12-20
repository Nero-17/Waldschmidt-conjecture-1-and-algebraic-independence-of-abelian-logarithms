import Q484.HeightFull.PicGeoAxisAction
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
open Q484.JointCrystal.WindowTorus
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra Q484.JointCrystal.WindowTorus.group

theorem picGeoAxisCoeff (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (b : K) (x : C.points) (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    [IsClosedImmersion zero] [GrpObj (picIdealTotal C L zero)]
    (inc : ∀ i : PicGeoPair e b x, 𝔸(Unit; i.W.toScheme) ⟶ L.left)
    (H : ∀ i : PicGeoPair e b x, IsPullback (𝔸(Unit; i.W.toScheme) ↘ i.W.toScheme)
      (inc i) i.W.ι L.hom)
    (coeff : ∀ (X : Over (Spec (.of K))) (i o : PicGeoPair e b x)
    (f : X.left ⟶ i.W.toScheme) (g : X.left ⟶ o.W.toScheme)
    (y z : X ⟶ picIdealTotal C L zero) (a c : Γ(X.left, ⊤)) (u : Γ(X.left, ⊤)ˣ),
    y.left ≫ (picIdealInc C L zero).left = homOfVector f (fun _ : Unit => a) ≫ inc i →
    (1 : X ⟶ picIdealTotal C L zero).left ≫ (picIdealInc C L zero).left =
      homOfVector g (fun _ : Unit => c) ≫ inc o →
    z.left ≫ (picIdealInc C L zero).left = homOfVector g (fun _ : Unit => u.val * c) ≫ inc o →
    ∃ κ : Γ(X.left, ⊤),
      (y*1).left ≫ (picIdealInc C L zero).left =
        homOfVector f (fun _ : Unit => κ * a * c) ≫ inc i ∧
      (y*z).left ≫ (picIdealInc C L zero).left =
        homOfVector f (fun _ : Unit => κ * a * (u.val * c)) ≫ inc i) :
    PicGeoAxisAction e b x L zero inc := by
  intro X i o f g y z a c u hy hone hz
  obtain ⟨κ,h₁,h₂⟩ := coeff X i o f g y z a c u hy hone hz
  rw [mul_one] at h₁
  have eq : homOfVector f (fun _ : Unit => a) =
      homOfVector f (fun _ : Unit => κ * a * c) := by
    apply (H i).hom_ext
    · rw [homOfVector_over, homOfVector_over]
    · exact hy.symm.trans h₁
  have ha : a = κ * a * c := by
    simpa only [homOfVector_appTop_coord] using
      congrArg (fun r : X.left ⟶ 𝔸(Unit; i.W.toScheme) => r.appTop (coord i.W.toScheme ())) eq
  have hc : κ * a * (u.val * c) = u.val * a :=
    (mul_left_comm (κ * a) u.val c).trans (congrArg (fun t => u.val * t) ha.symm)
  rw [hc] at h₂
  exact h₂

#print axioms picGeoAxisCoeff
end Q484.HeightFull
