import Q484.HeightFull.PicGeoClosed
import Q484.HeightFull.PicGeoPair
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

variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)

local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
variable {L : Over C.variety.left} {zero : C.variety.left ⟶ L.left}
private noncomputable def picGeoClosedLine (S : Scheme.{0}) : PicGeoLine S where
  M := fun {D} _ => Γ(D, ⊤)
  add := fun {D} _ => inferInstanceAs (AddCommGroup Γ(D, ⊤))
  modu := fun {D} _ => inferInstanceAs (Module Γ(D, ⊤) Γ(D, ⊤))
  b := fun {D} _ => LinearEquiv.refl Γ(D, ⊤) Γ(D, ⊤)

theorem picGeoClosedTriv {x : BK} (A : PicGeoTriv e b x L zero)
    (cover : ∀ y : C.variety.left, ∃ i : PicGeoPair e b x, y ∈ i.W) :
    zero ≫ L.hom = 𝟙 C.variety.left ∧ IsSeparated L.hom ∧
    LocallyOfFiniteType L.hom ∧ IsClosedImmersion zero := by
  apply picGeoClosed (L:=L) (zero:=zero)
  intro y
  obtain ⟨i,hy⟩ := cover y
  let P := picGeoClosedLine i.W.toScheme
  refine ⟨i.W,hy,P,P,picGeoLocalHom (A.localCoord i) P P,?_⟩
  rw [picGeoLocalHom_fst, LinearMap.zero_apply, map_zero]
  exact A.origin i
#print axioms picGeoClosedTriv
end Q484.HeightFull
