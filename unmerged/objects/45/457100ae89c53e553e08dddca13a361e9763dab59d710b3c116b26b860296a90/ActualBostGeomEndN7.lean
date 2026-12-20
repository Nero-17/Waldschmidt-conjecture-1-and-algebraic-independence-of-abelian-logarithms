import Q484.HeightFull.ActualBostAtlasEndN7
import Q484.HeightFull.ActualBostGeomSameN7
open IsDedekindDomain
open Q484.HeightGrid.Direct Q484.Signed Q484.Main Q484.Readout Q484.Crystal
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 13500000
set_option backward.isDefEq.respectTransparency true

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I]

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
variable [Nonempty I] 
local instance actualBostGeomEndN7LabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
local notation "Ku" => (upperMarks (I:=I))
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
open Q484.HeightGrid
variable [Algebra L ℂ]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData
open Q484.CompareFull Q484.MovingCompare Q484.Readout Q484.Upper
open Q484.Main Q484.Curve
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
open Q484.Tensor Q484.Quant Q484.OnePlaceFull Q484.Smooth Q484.Arch Q484.Criterion
open Q484.Mixed Q484.TraceNext Q484.TraceFull Q484.Spectral Q484.General Q484.Corners Q484.Compression
open Q484.ChartPhysical Q484.FourierCut Q484.OneEquation Q484.TraceComplex Q484.ExtensionsFull
open scoped NumberField
open Q484.HeightFull.MarkedArchClassical
open CategoryTheory.Limits Q484.HeightComplex
open Q484.Signed Q484.Stopping Q484.QuantTheta Q484.Perimeter IsLocalRing
open scoped CategoryTheory.Obj
set_option quotPrecheck false
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
noncomputable local instance (priority := high) actualBostGeomEndN7Decidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] Q484.JointCrystal.WindowTorus.group
open Q484.JointCrystal
attribute [local instance] ActionJinModel.group ActionJinModel.comm
open AlgebraicGeometry.AffineSpace ActualVectorAtlas
include I in
theorem actualBostGeomEndN7 (D₀ : WeierstrassCurve.Affine ℤ) (hD : D₀.Δ ≠ 0)
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp] :
    let g₂ := algebraMap ℚ L ((D₀.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ L ((D₀.c₆ : ℚ)/216)
    let ellShort : (markedShort g₂ g₃).IsElliptic := rankShortField D₀ hD L
    let dimension := Fintype.card (Col I (PairIndex I))
    ∀ {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
      {F : Type} [Field F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ]
      [DecidableEq ℂ] [(((markedShort g₂ g₃).baseChange F).baseChange ℂ).toProjective.IsElliptic]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (origin : ActionJinOrigin jin)
    (formula : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ
    ∀ x y : Over.mk (fieldSpecMap L ℂ) ⟶ jin.X,
      ∀ P Q R : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ).toProjective,
        Normalized (L := ℂ) (K := L) (I := Fin 3) (x.left ≫ jin.i) P.val →
        Normalized (L := ℂ) (K := L) (I := Fin 3) (y.left ≫ jin.i) Q.val →
        Normalized (L := ℂ) (K := L) (I := Fin 3) ((x*y).left ≫ jin.i) R.val →
        vectorCubicCases ((((markedShort g₂ g₃).baseChange L).baseChange ℂ).toProjective).a₄ P.val Q.val R.val)
    (iso : jin.X ≅ A.variety) (ih : IsMonHom iso.hom) (ii : IsMonHom iso.inv)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (ha : IsAffineOpen (actionPolarOpen e (markedShort g₂ g₃).a₆))
    (E : VectorExtension A) {X : Scheme.{0}} (atlasProjection : X ⟶ A.variety.left)
    (total : E.total = Over.mk (atlasProjection ≫ A.variety.hom)) (proj : HEq E.projection.left atlasProjection)
    (degreeE : E.degree = 1)
    (source : VectorExtension (actualBostGeomBaseN7 A (AlgebraicClosure L)))
    (degreeSource : source.degree = 1)
    (q : ∀ G : VectorExtension A, ActualBostGeomHomN7 source
      (fun s => actualBostGeomBaseMapN7 A (AlgebraicClosure L) s) G)
    (unique : ∀ G (g : ActualBostGeomHomN7 source
      (fun s => actualBostGeomBaseMapN7 A (AlgebraicClosure L) s) G), g = q G)
    (pushout : ∀ (G : VectorExtension A)
      (g : ActualBostGeomHomN7 source (fun s => actualBostGeomBaseMapN7 A (AlgebraicClosure L) s) G)
      (coeff : Fin G.degree → AlgebraicClosure L),
      (∀ k, coeff k * actualBostGeomValueN7 (q E) ⟨0,by omega⟩ = actualBostGeomValueN7 g k) →
      ∃ f : ActualArrowOver E G (AlgebraicClosure L),
        actualBostGeomPostN7 (q E) f = g ∧ actualBostAll f coeff)
    (d : Γ((((e ⁻¹ᵁ U L 2) ⊓ (actionPolarOpen e (markedShort g₂ g₃).a₆) : A.variety.left.Opens)).toScheme,⊤))
    (l : (((e ⁻¹ᵁ U L 2) ⊓ (actionPolarOpen e (markedShort g₂ g₃).a₆) : A.variety.left.Opens)).toScheme ⟶ ((e ⁻¹ᵁ U L 2)).toScheme) (r : (((e ⁻¹ᵁ U L 2) ⊓ (actionPolarOpen e (markedShort g₂ g₃).a₆) : A.variety.left.Opens)).toScheme ⟶ ((actionPolarOpen e (markedShort g₂ g₃).a₆)).toScheme)
    (hl : l ≫ ((e ⁻¹ᵁ U L 2)).ι = (((e ⁻¹ᵁ U L 2) ⊓ (actionPolarOpen e (markedShort g₂ g₃).a₆) : A.variety.left.Opens)).ι) (hr : r ≫ ((actionPolarOpen e (markedShort g₂ g₃).a₆)).ι = (((e ⁻¹ᵁ U L 2) ⊓ (actionPolarOpen e (markedShort g₂ g₃).a₆) : A.variety.left.Opens)).ι)
    (hd : d * r.appTop (actionPolarParam e (markedShort g₂ g₃).a₆) = 1)
    (i : 𝔸(Unit; ((e ⁻¹ᵁ U L 2)).toScheme) ⟶ X) (j : 𝔸(Unit; ((actionPolarOpen e (markedShort g₂ g₃).a₆)).toScheme) ⟶ X)
    (hi₀ : IsPullback (𝔸(Unit; ((e ⁻¹ᵁ U L 2)).toScheme) ↘ ((e ⁻¹ᵁ U L 2)).toScheme) i ((e ⁻¹ᵁ U L 2)).ι atlasProjection)
    (hj : IsPullback (𝔸(Unit; ((actionPolarOpen e (markedShort g₂ g₃).a₆)).toScheme) ↘ ((actionPolarOpen e (markedShort g₂ g₃).a₆)).toScheme) j ((actionPolarOpen e (markedShort g₂ g₃).a₆)).ι atlasProjection)
    (glue : picGeoGlueFirst (e ⁻¹ᵁ U L 2) (actionPolarOpen e (markedShort g₂ g₃).a₆) ≫ i = second (e ⁻¹ᵁ U L 2) (actionPolarOpen e (markedShort g₂ g₃).a₆) d ≫ j)

    (exp : ℂ →+ ((((markedShort g₂ g₃).baseChange F).baseChange ℂ).toProjective).toAffine.Point) (a b u v : ℂ) (hi : LinearIndependent ℝ ![a,b])
    {S : ℂ → ℂ} (diff : Differentiable ℂ S) (one : deriv S 0 = 1)
    (norm : deriv (deriv S) 0 = 0)
    (zeros : ∀ z, S z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (first : ∀ z, S (z+a) = -Complex.exp (u*(z+a/2)) * S z)
    (second : ∀ z, S (z+b) = -Complex.exp (v*(z+b/2)) * S z)
    (kernel : ∀ z, exp z = 0 ↔ z ∈ (⟨a,b,hi⟩ : PeriodPair).lattice)
    (aff : ∀ z ∉ (⟨a,b,hi⟩ : PeriodPair).lattice, ∃ h, exp z =
      .some ((⟨a,b,hi⟩ : PeriodPair).weierstrassP z)
        ((⟨a,b,hi⟩ : PeriodPair).derivWeierstrassP z/2) h)
    (_ : entry75LatticeExistence) (_ : entry75ShortUniformization) (_ : ActionArchSigma),
    (∀ σ : L →+* ℂ, ∃ P, SignedPointPeriod ((D₀.map (Int.castRingHom L)).map σ) P) ∧
    ∃ (_ : GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)) (_ : IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆))
    (_ : Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom) (_ : GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom),
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) L := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆
    let closed : IsClosedImmersion e := (actionArchCommon g₂ g₃).1
    rankStopUniformResultN6 (A:=A) (I:=I) e g₂ g₃ prime Cp dimension := by
  intro g₂ g₃ ellShort dimension A e closed F fieldF algLF algFC tower dec ell
    jin origin formula iso ih ii image he ha E X atlasProjection total proj degreeE source degreeSource q unique pushout d l r hl hr hd
    i j hi₀ hj glue exp a b u v hi S diff one norm zeros first second kernel aff lattice unif sigma
  have cmp := actualBostGeomSameN7 (L:=AlgebraicClosure L) E degreeE source degreeSource q unique pushout
  exact actualBostAtlasEndN7 (I:=I) (L:=L) D₀ hD prime Cp (A:=A) e (F:=F)
    jin origin formula iso ih ii image he ha E atlasProjection total proj cmp d l r hl hr hd
    i j hi₀ hj glue exp a b u v hi diff one norm zeros first second kernel aff lattice unif sigma

#print axioms actualBostGeomEndN7
end Q484.HeightFull
