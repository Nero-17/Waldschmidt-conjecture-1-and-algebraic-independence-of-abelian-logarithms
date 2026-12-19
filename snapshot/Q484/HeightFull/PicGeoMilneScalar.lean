import Q484.HeightFull.PicGeoAtlasReal
import Q484.HeightFull.PicIdealExtension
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

theorem picGeoMilneScalar (L : Over C.variety.left) (a : E)
    (vec : (ℂ →ₗ[ℂ] ℂ) ≃ PicGeoPt L.hom a.toMul.left)
    (U : C.variety.left.Opens) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    {j : 𝔸(Unit; U.toScheme) ⟶ L.left}
    (H : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) j U.ι L.hom)
    (s t : ℂ) (ht : t ≠ 0)
    (normal : ∀ g, g s = picGeoPointCoord L a U ha (picGeoLocalPullback H) (vec g) * t)
    (v : ℂ →ₗ[ℂ] ℂ) (l : ℂˣ)
    (y : Spec (.of ℂ) ⟶ L.left)
    (act : ∀ z : Γ(Spec (.of ℂ), ⊤),
      homOfVector (vectorOpenPoint C U a ha).left (fun _ : Unit => z) ≫ j = (vec v).val →
      y = homOfVector (vectorOpenPoint C U a ha).left
        (fun _ : Unit => picGeoComplexRing.symm (l : ℂ) * z) ≫ j) :
    y = (vec ((l : ℂ) • v)).val := by
  let c := picGeoPointCoord L a U ha (picGeoLocalPullback H)
  have hs : c (vec ((l : ℂ) • v)) = (l : ℂ) * c (vec v) := by
    apply mul_right_cancel₀ ht
    rw [mul_assoc]
    exact (normal ((l : ℂ) • v)).symm.trans (congrArg (fun z => (l : ℂ) * z) (normal v))
  refine (act _ (picGeoPointPullback L a U ha H (vec v))).trans ?_
  have eq : picGeoComplexRing.symm (l : ℂ) * picGeoComplexRing.symm (c (vec v)) =
      picGeoComplexRing.symm (c (vec ((l : ℂ) • v))) := by rw [hs,map_mul]
  exact (congrArg (fun z : Γ(Spec (.of ℂ), ⊤) =>
    homOfVector (vectorOpenPoint C U a ha).left (fun _ : Unit => z) ≫ j) eq).trans
    (picGeoPointPullback L a U ha H (vec ((l : ℂ) • v)))

variable [GrpObj (Q484.Mixed.schemeTorus K Unit)]
theorem picGeoMilneAtlas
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
    (axis : schemeTorus K Unit ⟶ picIdealTotal C L zero)
    [IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ picIdealTotal C L zero from axis)]
    (sq : IsPullback axis (lineBase _) (picIdealProj C L zero) (1 : Over.mk (𝟙 _) ⟶ C.variety))
    (act : ∀ a : E, ∃ (i : PicGeoPair e b x) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W),
      ∀ (y : schemePoints (picIdealTotal C L zero) (Over.mk (fieldSpecMap K ℂ)))
        (z : Γ(Spec (.of ℂ), ⊤)),
        homOfVector (vectorOpenPoint C i.W a ha).left (fun _ : Unit => z) ≫ inc i =
          y.toMul.left ≫ (picIdealInc C L zero).left → ∀ l : ℂˣ,
        (y.toMul * (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ axis)).left ≫
          (picIdealInc C L zero).left =
          homOfVector (vectorOpenPoint C i.W a ha).left
            (fun _ : Unit => picGeoComplexRing.symm (l : ℂ) * z) ≫ inc i) :
    PicIdealMilne (C:=C) L zero vec := by
  refine ⟨inferInstance,inferInstance,inferInstance,axis,inferInstance,sq,?_⟩
  intro y a v hy l
  obtain ⟨i,ha,hm⟩ := act a
  exact picGeoMilneScalar L a (vec a) i.W ha (H i) (i.s a) _ (nz i a ha).2 (normal i a ha)
    v l _ (fun z hz => hm y z (hz.trans hy.symm) l)

#print axioms picGeoMilneScalar
#print axioms picGeoMilneAtlas
end Q484.HeightFull
