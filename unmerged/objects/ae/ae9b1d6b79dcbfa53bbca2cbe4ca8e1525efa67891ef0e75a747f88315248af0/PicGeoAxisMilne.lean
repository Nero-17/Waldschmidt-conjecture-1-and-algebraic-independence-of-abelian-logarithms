import Q484.HeightFull.PicGeoAxisKernel
import Q484.HeightFull.PicGeoAxisBase
import Q484.HeightFull.PicGeoAxisOrigin
import Q484.HeightFull.PicGeoAxisLinear
import Q484.HeightFull.PicGeoChartAvoid
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

attribute [local instance] Q484.JointCrystal.WindowTorus.group
open Q484.JointCrystal.WindowTorus
theorem picGeoAxisMilne
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K) (x : C.points)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) [IsClosedImmersion zero]
    (vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ PicGeoPt L.hom a.toMul.left)
    (inc : ∀ i : PicGeoPair e b x, 𝔸(Unit; i.W.toScheme) ⟶ L.left)
    (H : ∀ i : PicGeoPair e b x, IsPullback (𝔸(Unit; i.W.toScheme) ↘ i.W.toScheme)
      (inc i) i.W.ι L.hom)
    (nz : ∀ i : PicGeoPair e b x, ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W →
      i.s a ≠ 0 ∧ i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x) ≠ 0)
    (normal : ∀ (i : PicGeoPair e b x) (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W)
        (g : ℂ →ₗ[ℂ] ℂ), g (i.s a) =
          picGeoPointCoord L a i.W ha (picGeoLocalPullback (H i)) (vec a g) *
            i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x))
    [GrpObj (picIdealTotal C L zero)] [IsCommMonObj (picIdealTotal C L zero)]
    [IsMonHom (picIdealProj C L zero)]
    (cover : ∀ y : C.variety.left, ∃ i : PicGeoPair e b x, y ∈ i.W)
    (hz : ∀ i : PicGeoPair e b x, i.W.ι ≫ zero =
      homOfVector (𝟙 i.W.toScheme) (fun _ : Unit => 0) ≫ inc i)
    (act : PicGeoAxisAction e b x L zero inc) : PicIdealMilne (C:=C) L zero vec := by
  let T : PicGeoTriv e b x L zero :=
    ⟨fun i => picGeoLocalPullback (H i),fun i => (picGeoLocalPullback_zero (H i)).trans (hz i).symm⟩
  have sec := (picGeoClosedTriv e b T cover).1
  obtain ⟨o,ho⟩ := cover ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ C.variety).left (⊥ : PrimeSpectrum K))
  obtain ⟨p,hp⟩ := picGeoAxisBase C o.W ho
  obtain ⟨d,hd⟩ := picGeoAxisOrigin C L zero sec o.W p hp (inc o) (H o) (hz o)
  obtain ⟨linear,nat,calcLine⟩ := picGeoAxisLinear C L o.W p hp (inc o) (H o) d
  have avoid (X : Over (Spec (.of K))) (a : Γ(X.left, ⊤)) :
      IsUnit a ↔ Set.range (linear X a).val ⊆ (Set.range zero)ᶜ := by
    rw [calcLine,← picGeoChartAvoid L zero sec o.W (inc o) (H o) (hz o)]
    exact ⟨fun h => h.mul (d.isUnit.map X.hom.appTop.hom),fun h => isUnit_of_mul_isUnit_left h⟩
  obtain ⟨axis,hi,sq,fac⟩ := picGeoAxisActionKernel e b x L zero inc act o p d hd linear nat calcLine avoid
  let _ := hi
  refine picGeoMilneAtlas e b x L zero vec inc H nz normal axis sq ?_
  intro a
  obtain ⟨i,ha⟩ := cover (a.toMul.left (⊥ : PrimeSpectrum ℂ))
  refine ⟨i,ha,?_⟩
  intro y z hy l
  let X := Over.mk (fieldSpecMap K ℂ)
  let q := unitPoint K ℂ Unit (fun _ => Additive.ofMul l)
  have eq := act X i o (vectorOpenPoint C i.W a ha).left (X.hom ≫ p)
    y.toMul (q ≫ axis) z (X.hom.appTop d.val) (pointEquiv K Unit X q ())
    hy.symm (hd X) (fac X q)
  have hu : (pointEquiv K Unit X q ()).val = picGeoComplexRing.symm (l : ℂ) :=
    picIdealComplex K l
  rw [hu] at eq
  exact eq
#print axioms picGeoAxisMilne
end Q484.HeightFull

