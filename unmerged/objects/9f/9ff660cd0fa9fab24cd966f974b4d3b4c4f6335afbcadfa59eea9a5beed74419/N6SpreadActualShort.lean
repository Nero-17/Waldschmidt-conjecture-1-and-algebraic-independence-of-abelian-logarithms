import Q484.HeightFull.N6SpreadToriReduced
import Q484.HeightFull.ActionJinElim
import Q484.HeightFull.ActionPicLines
import Q484.SingleCrystal.WindowTorusLaw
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
local instance n6SpreadActualShortLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) n6SpreadActualShortDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] Q484.JointCrystal.WindowTorus.group
def rankStopShortResultN6 {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L)
    [IsClosedImmersion e] (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (points : I → (markedShort g₂ g₃).Point) (d : ℕ) : Prop :=
      ∃ φ₀ : A.points →+ (markedShort g₂ g₃).Point,
      Function.Injective φ₀ ∧ ∃ sur : Function.Surjective (fun x : A.points => φ₀ x),
      (∀ z x y h, φ₀ z = .some x y h →
        ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
          pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1]) ∧
      ∃ E : VectorExtension A, E.universal ∧ E.degree = 1 ∧
      VectorAffineModel (A:=A) e ![0,0,0,((markedShort g₂ g₃)).a₄,((markedShort g₂ g₃)).a₆] ∧
      ∃ (t : ∀ k, standardObject A e k ⟶ E.total) (c : Fin E.degree → L) (k : Fin E.degree),
        (∀ i, t i ≫ E.projection = standardMap A e i) ∧ c k ≠ 0 ∧
        VectorArchReadout e E t c k ∧
        Nonempty (∀ σ : L →+* ℂ, letI : Algebra L ℂ := σ.toAlgebra; MarkedArchClassical E e t (c k) g₂) ∧
        letI := markedArchElliptic g₂ g₃;
        ∃ data : MarkedArchClassical E e t (c k) g₂,
      ∃ injΛ : Function.Injective (fun x => data.Λ x),
      ∃ period : PeriodPair, (∀ z, data.S z = 0 ↔ z ∈ period.lattice) ∧
      0 < (data.periods.a / data.periods.b).im ∧
      data.X = FW.wp data.periods ∧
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
    ∃ (lg : (markedShort g₂ g₃).Point → ℂ) (extn : SigmaExtension (markedShort g₂ g₃).Point L),
      (∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a) ∧
      (∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
        sigmaMultiply data.S (lg a) (lg b) (lg c)) ∧
    ∀ (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
      (order : ℕ) (hr₀ : 0 < order)
      (pic : ∀ x : A.points, x ≠ 0 →
        ∃ (T : Over (Spec (.of L))) (_ : GrpObj T) (_ : IsCommMonObj T)
          (πT : T ⟶ A.variety) (_ : IsMonHom πT), Nonempty (ActionPicBundle πT e x))
      (nx₀ : ∀ i, markedX (points i) ≠ 0) (ny₀ : ∀ i, markedY (points i) ≠ 0)
      (dlmf : DlmfZetaPrime)
      (compact : FW.RainerCompact data.periods) (hI : ∃ y : L, y^2 = -1)
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
      (D : IntermediateField L K) [FiniteDimensional L D]
    (uniform : RankMilneRealUniformization)
    (descent : ActionSubReferences L K)
    (complement : ActionComplement L) (inverse : ActionIsogenyInverse L)
    (lower : ∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R K)
    ,
    rankStopToriReducedN6 E e t (c k) g₂ g₃ prime Cp φ₀ sur points data injΛ u proj lg d order τK D

theorem rankStopActualShortN6 (D₀ : WeierstrassCurve.Affine ℤ) (hD : D₀.Δ ≠ 0)
    (R : I → (D₀.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ R)
    (m : ℕ) (hm : 0 < m)
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp] :
    let g₂ := algebraMap ℚ L ((D₀.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ L ((D₀.c₆ : ℚ)/216)
    let ellShort : (markedShort g₂ g₃).IsElliptic := rankShortField D₀ hD L
    let points : I → (markedShort g₂ g₃).Point := fun i => rankFrameImage D₀ hD L (m • R i)
    let d := Fintype.card (Col I (PairIndex I))
    ∀ (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) (_ : ActionJinClassification jin),
    ∃ (_ : GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)) (_ : IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆))
    (_ : Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom) (_ : GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom),
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) L := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆
    let closed : IsClosedImmersion e := (actionArchCommon g₂ g₃).1
    ∀ (family : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ; ∃ r : VectorArchInput (A:=A) e (markedShort g₂ g₃), ∀ z, r.S z ≠ 0 →
         HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z),
    rankStopShortResultN6 (A:=A) e g₂ g₃ prime Cp points d := by
  intro g₂ g₃ ellShort points d jin fm
  obtain ⟨g,comm,smooth,connected,cl,_⟩ := actionJinExists jin fm
  refine ⟨g,comm,smooth,connected,?_⟩
  intro A e closed arch
  have he : e ≫ projection (Fin 3) L = A.variety.hom := (actionArchCommon g₂ g₃).2.1
  have image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) :=
    (vectorCubicClosed _ _).2.2.1
  have run := rankStopActualBaseN6 (L:=L) D₀ hD R free m hm prime Cp cl arch
  unfold rankStopBaseResultN6 at run
  unfold rankStopShortResultN6
  refine Exists.imp (fun φ₀ mapData => ?_) run
  refine And.imp_right (fun surData => ?_) mapData
  refine Exists.imp (fun sur compat => ?_) surData
  refine And.imp_right (fun ext => ?_) compat
  refine Exists.imp (fun E extData => ?_) ext
  refine ⟨extData.1,extData.2.1,extData.2.2.1,?_⟩
  refine Exists.imp (fun t ht => ?_) extData.2.2.2
  refine Exists.imp (fun c hcoef => ?_) ht
  refine Exists.imp (fun k hk => ?_) hcoef
  refine ⟨hk.1,hk.2.1,hk.2.2.1,hk.2.2.2.1,?_⟩
  letI := markedArchElliptic g₂ g₃
  refine Exists.imp (fun data analytic => ?_) hk.2.2.2.2
  refine Exists.imp (fun injΛ hdata => ?_) analytic
  refine Exists.imp (fun period hper => ?_) hdata
  refine ⟨hper.1,hper.2.1,hper.2.2.1,hper.2.2.2.1,hper.2.2.2.2.1,?_⟩
  refine Exists.imp (fun u hu => ?_) hper.2.2.2.2.2
  refine ⟨hu.1,?_⟩
  intro proj
  refine ⟨hu.2.1,hu.2.2.1,hu.2.2.2.1,hu.2.2.2.2.1,?_⟩
  refine Exists.imp (fun lg hlg => ?_) hu.2.2.2.2.2
  refine Exists.imp (fun extn hσ => ?_) hlg
  refine ⟨hσ.1,hσ.2.1,?_⟩
  intro place _ _ order hr₀ pic nx₀ ny₀ dlmf compact hI K _ _ _ _ _ τK D _ uniform descent complement inverse lower
  have rational := (rankStopActualRational D₀ hD L R free m hm).2
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨Col.scalar⟩
  have lines := actionPicLines (C:=A) e g₂ g₃ he image u hu.1 pic
  exact rankStopToriReduced_of_resultN6 E e t (c k) g₂ g₃ prime Cp φ₀ sur points data injΛ u proj lg d order τK D
    he ⟨_,rfl⟩ ⟨_,rfl⟩ rational image uniform descent complement inverse lower hd
    (hσ.2.2 place order hr₀ (Q484.JointCrystal.WindowTorus.law L) lines nx₀ ny₀ dlmf compact hI τK D)

#print axioms rankStopActualShortN6
end Q484.HeightFull

