import Q484.HeightComplex.PoleTorus
import Q484.HeightComplex.VectorMarkedGalois
import Q484.HeightComplex.SchemeAffine
import Q484.HeightComplex.MarkedPhysicalGalois
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 4800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {L F I R : Type} [Field L] [Field F] [Algebra L F] [DecidableEq F]
  {J : I → Type}
  {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap L F))
local notation "Tgt" => schemePoints B (Over.mk (fieldSpecMap L F))
local notation "Idx" => I ⊕ (Bool × Fin 2)
structure MarkedProjectionData {L I : Type} [Field L] (G B : Over (Spec (.of L))) [GrpObj G] [IsCommMonObj G]
    [GrpObj B] [IsCommMonObj B] (F : Type) [Field F] [Algebra L F] (J : I → Type) where
  baseMap : I → (G ⟶ B)
  isMon : ∀ i, IsMonHom (baseMap i)
  mark : ∀ i, J i → schemePoints B (Over.mk (𝟙 (Spec (.of L))))
  curve : WeierstrassCurve.Affine L
  affineOpen : B.left.Opens
  affineX : Γ(B.left,affineOpen)
  affineY : Γ(B.left,affineOpen)
  nonsingular : ∀ z : schemePoints B (Over.mk (fieldSpecMap L F)),
    ∀ hz : z.toMul.left (⊥ : PrimeSpectrum F) ∈ affineOpen,
      (curve.baseChange F).Nonsingular (sectionValue affineOpen affineX z.toMul.left hz)
        (sectionValue affineOpen affineY z.toMul.left hz)
namespace MarkedProjectionData
variable (D : MarkedProjectionData G B F J)
def base (z : Src) (i : I) : Tgt :=
  letI := D.isMon i
  mapFieldPoints (D.baseMap i) z
def marks (i : I) (j : J i) : Tgt :=
  restrictPoints B (fieldPointArrow L F) (D.mark i j)
def affine := hpSchemeAffine D.curve D.affineOpen D.affineX D.affineY D.nonsingular
theorem base_map (g : F ≃ₐ[L] F) (z : Src) (i : I) :
    g • D.base z i = D.base (g • z) i := by
  letI := D.isMon i
  exact (mapFieldPoints_smul (D.baseMap i) g z).symm
theorem marks_map (g : F ≃ₐ[L] F) (i : I) (j : J i) :
    g • D.marks i j = D.marks i j := smul_extendPoints g (D.mark i j)
theorem affine_map (g : F ≃ₐ[L] F) (z : Tgt) :
    D.affine (g • z) = WeierstrassCurve.Affine.Point.map (W' := D.curve) g.toAlgHom (D.affine z) :=
  hpSchemeAffine_map D.curve D.affineOpen D.affineX D.affineY D.nonsingular g z
end MarkedProjectionData
end
end Q484.Height
