import Q484.HeightFull.ActualVectorAtlasRead
import Q484.Projection.VeroneseGlue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {S X D T : Scheme.{0}}

theorem pullCoord (U : S.Opens) (p : D ⟶ U.toScheme) (a : T ⟶ D) (z : Γ(D,⊤)) :
    a ≫ homOfVector p (fun _ : Unit => z) =
      homOfVector (a ≫ p) (fun _ : Unit => a.appTop z) := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc,homOfVector_over,homOfVector_over]
  · intro k
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,
      homOfVector_appTop_coord,homOfVector_appTop_coord]

theorem sameChart (U : S.Opens) (i : 𝔸(Unit; U.toScheme) ⟶ X)
    {D E : Scheme.{0}} (p : D ⟶ U.toScheme) (q : E ⟶ U.toScheme)
    (a : T ⟶ D) (b : T ⟶ E) (z : Γ(D,⊤)) (w : Γ(E,⊤))
    (h : (a ≫ p) ≫ U.ι = (b ≫ q) ≫ U.ι) (e : a.appTop z = b.appTop w) :
    a ≫ homOfVector p (fun _ : Unit => z) ≫ i =
      b ≫ homOfVector q (fun _ : Unit => w) ≫ i := by
  rw [← Category.assoc,← Category.assoc b,pullCoord,pullCoord,(cancel_mono U.ι).mp h,e]

variable (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)

theorem crossChart (d : Γ((I₀).toScheme,⊤))
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    {D E : Scheme.{0}} (p : D ⟶ U.toScheme) (q : E ⟶ V.toScheme)
    (a : T ⟶ D) (b : T ⟶ E) (z : Γ(D,⊤)) (w : Γ(E,⊤))
    (h : (a ≫ p) ≫ U.ι = (b ≫ q) ≫ V.ι)
    (e : ∀ x : T ⟶ (I₀).toScheme, x ≫ (I₀).ι = (a ≫ p) ≫ U.ι →
      b.appTop w = a.appTop z + x.appTop d) :
    a ≫ homOfVector p (fun _ : Unit => z) ≫ i =
      b ≫ homOfVector q (fun _ : Unit => w) ≫ j := by
  have hr : Set.range ((a ≫ p) ≫ U.ι) ⊆ Set.range (I₀).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    constructor
    · exact ((a ≫ p) y).property
    · rw [h]
      exact ((b ≫ q) y).property
  let x := IsOpenImmersion.lift (I₀).ι ((a ≫ p) ≫ U.ι) hr
  have hx : x ≫ (I₀).ι = (a ≫ p) ≫ U.ι := IsOpenImmersion.lift_fac _ _ _
  rw [← Category.assoc,← Category.assoc b,pullCoord,pullCoord,e x hx]
  exact changeChart U V d i j glue x _ _ hx (hx.trans h) _

#print axioms crossChart
end
end Q484.HeightFull.ActualVectorAtlas
