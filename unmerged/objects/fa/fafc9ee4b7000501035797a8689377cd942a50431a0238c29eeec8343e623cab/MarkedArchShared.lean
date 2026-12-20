import Q484.HeightFull.MarkedArchEquiv
import Q484.HeightFull.MarkedArchProjected
import Q484.HeightFull.MarkedArchLogBase
import Q484.HeightFull.MarkedArchSigmaExists
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
variable {K : I → Type} [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
variable [∀ i, Fintype (K i)]
open Q484.HeightGrid
variable [Algebra L ℂ]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData

open Q484.Main Q484.Curve
include he in
theorem markedArchShared (c g₂ g₃ : L)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (input : VectorArchInput e (markedShort g₂ g₃))
    (data : MarkedArchClassical E e s c g₂) :
    ∃ u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point,
    (∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j) ∧
    let proj := (markedTransport (markedComplexCurve (F:=L) g₂ g₃)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC)
    (∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h) ∧
    (∀ z, data.S z = 0 ↔ proj z = 0) ∧
    (∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z) ∧ Function.Surjective proj ∧
    ∃ (lg : (markedShort g₂ g₃).Point → ℂ) (D : SigmaExtension (markedShort g₂ g₃).Point L),
      (∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a) ∧
      ∀ a b c, algebraMap L ℂ ((D.μ a b c).toMul : L) =
        sigmaMultiply data.S (lg a) (lg b) (lg c) := by
  obtain ⟨u,rep⟩ := markedArchEquiv e g₂ g₃ he image input
  refine ⟨u,rep,?_⟩
  intro proj
  let move := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
  have eqz (z : ℂ) : proj z = 0 ↔ data.projC z = 0 := by
    change move (u (data.projC z)) = 0 ↔ _
    rw [map_eq_zero_iff _ move.injective,map_eq_zero_iff _ u.injective]
  have affine := markedArchProjected E e s c g₂ g₃ data u rep
  have zeros := fun z => (data.hz z).trans (eqz z).symm
  have exactness := fun z => (eqz z).trans (data.exactness z)
  have surj : Function.Surjective proj := move.surjective.comp (u.surjective.comp data.onto)
  obtain ⟨lg,law,⟨d⟩⟩ := markedArchLogBase g₂ g₃ data.disc proj affine zeros data.h exactness data.ode surj
  obtain ⟨D,realize⟩ := markedArchSigmaExists d
  exact ⟨affine,zeros,exactness,surj,lg,D,law,realize⟩
#print axioms markedArchShared
end Q484.HeightFull
