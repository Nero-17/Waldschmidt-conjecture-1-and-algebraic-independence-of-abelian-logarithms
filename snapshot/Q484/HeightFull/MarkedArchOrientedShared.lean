import Q484.HeightComplex.MarkedArchDirection
import Q484.HeightFull.MarkedArchNormalizedShared
import Q484.HeightFull.MarkedArchShared
import Q484.HeightFull.MarkedArchNormalized
import Q484.HeightFull.VectorArchShort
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
theorem markedArchOrientedShared (deg : E.degree = 1) (c : Fin E.degree → L) (j : Fin E.degree)
    (hn : c j ≠ 0) (readout : VectorArchReadout e E s c j)
    (g₂ g₃ : L)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (r : VectorArchInput e (markedShort g₂ g₃))
    (normalized : ∀ z, r.S z ≠ 0 → HasDerivAt (fun w => deriv r.S w / r.S w)
      (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) :
    ∃ data : MarkedArchClassical E e s (c j) g₂,
      0 < (data.periods.a / data.periods.b).im ∧
      data.X = FW.wp data.periods ∧
      data.X = (⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP ∧
      data.ζ = (fun w => deriv r.S w / r.S w) ∧ data.S = r.S ∧
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧
      (∀ z w, E.project _ (data.expV (z,w)) = data.projC z) ∧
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
  obtain ⟨d,ep,ex,ez,es,hζ,hproj,_⟩ :=
    markedArchNormalizedShared E e he s deg c j hn readout g₂ g₃ image r normalized
  have hx : d.X = FW.wp d.periods := by
    rw [ep,ex]
    exact vectorArchWp r.a r.b r.hi
  obtain ⟨data,horient,hX,hx',_,hs',hz',hp',he',_,_⟩ := markedArchDirection d hx
  refine ⟨data,horient,hX,hx'.trans ex,hz'.trans ez,hs'.trans es,?_,?_,
    markedArchShared E e he s (c j) g₂ g₃ image r data⟩
  · rw [hs',hz',hx']
    exact hζ
  · rw [he',hp']
    exact hproj
#print axioms markedArchOrientedShared
end Q484.HeightFull
