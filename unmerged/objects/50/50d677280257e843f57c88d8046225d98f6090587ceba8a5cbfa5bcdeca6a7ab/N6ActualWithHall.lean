import Q484.HeightFull.N6Family
import Q484.HeightFull.Rank61AllComplex
import Q484.HeightFull.N6SpreadActualUniform
import Q484.HeightFull.ActionArchInput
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
local instance hallN6ActualWithHalln6SpreadActualClassicalLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) hallN6ActualWithHalln6SpreadActualClassicalDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] Q484.JointCrystal.WindowTorus.group
open Q484.JointCrystal
include I in
open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed Q484.JointCrystal Q484.Signed.Direct Matrix MvPolynomial
def n6UniformWithHall {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L)
    [IsClosedImmersion e] (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (d : ℕ) : Prop :=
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
        (    ∃ data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e t (c k) g₂,
            (∀ σ : L →+* ℂ, letI := σ.toAlgebra
              0 < ((data σ).periods.a / (data σ).periods.b).im ∧
              (data σ).X = FW.wp (data σ).periods ∧
              ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z) ∧
            ∀ {F B I : Type} [Field F] [NumberField F] [Algebra L F]
              [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [DecidableEq (PairIndex I)]
              [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
              {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
              (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I),
            ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N), ∀ ρ : F →ₐ[ℚ] ℂ,
            let σ := ρ.toRingHom.comp (algebraMap L F)
            letI := σ.toAlgebra
            let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
            ∃ hτ : U.det ≠ 0,
            let Ω := canonicalFrame U hτ
            (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
            U.det = twistTau ∧
            (∀ {d : ℕ} (e₁ : Fin d ≃ SingleCol I (PairIndex I))
              (perm₀ : Equiv.Perm (Multiplicative (Fin d → ZMod N)))
              (β' : killedBy N B ≃+ ZMod N × ZMod N) (t : Multiplicative (Fin d → ZMod N)),
              let w := ((perm₀ t).toAdd ∘ e₁.symm) ∘ collapseCol
              let w' := chosenBasisChange β β' (r ρ) w
              (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
              ((∀ i, chosenGeneratorBase β' w' i ≠ 0) ↔ (∀ i, chosenGeneratorBase β w i ≠ 0)) ∧
              (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
                Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
                  (2 * Real.pi * Complex.I / (N:ℂ))))) ∧
              ∀ (x : MarkParam I (PairIndex I) → ℂ) (n : ℂ) (hn : n ≠ 0),
              let M := singleMatrix (markedIncrementMatrix row col x n hn Ω U hτ)
              IsUnit M ∧ twistTau • M =
                singleMatrix (samplePeriodMatrix I (PairIndex I) U) *
                  (singleTransport row col F).map (MvPolynomial.eval₂Hom ρ.toRingHom x)) ∧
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
    ∀ (points : I → (markedShort g₂ g₃).Point) (_ : LinearIndependent ℤ points)
    (_ : ∀ i, ∃ a b : ℚ, markedX (points i) = algebraMap ℚ L a ∧ markedY (points i) = algebraMap ℚ L b)
    (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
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

include I in
theorem n6ActualWithHall (D₀ : WeierstrassCurve.Affine ℤ) (hD : D₀.Δ ≠ 0)
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp] :
    let g₂ := algebraMap ℚ L ((D₀.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ L ((D₀.c₆ : ℚ)/216)
    let ellShort : (markedShort g₂ g₃).IsElliptic := rankShortField D₀ hD L
    let d := Fintype.card (Col I (PairIndex I))
    ∀ (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) (_ : ActionJinClassification jin)
      (_ : ActionArchLaw g₂ g₃ jin) (_ : entry75LatticeExistence)
      (_ : entry75ShortUniformization) (_ : ActionArchSigma),
    ∃ (_ : GrpObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)) (_ : IsCommMonObj (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆))
    (_ : Smooth (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom) (_ : GeometricallyConnected (vectorCubic ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆).hom),
    let A := vectorCubicAbelianClassical ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆ (vectorCubicConnected ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆)
    let e : A.variety.left ⟶ space (Fin 3) L := vectorCubicEmbedding ((markedShort g₂ g₃)).a₄ ((markedShort g₂ g₃)).a₆
    let closed : IsClosedImmersion e := (actionArchCommon g₂ g₃).1
    n6UniformWithHall (A:=A) (I:=I) e g₂ g₃ prime Cp d := by
  intro g₂ g₃ ellShort d jin fm archLaw lattice unif sigma
  obtain ⟨g,comm,smooth,connected,cl,iso,hi,hi',hp⟩ := actionJinExists jin fm
  refine ⟨g,comm,smooth,connected,?_⟩
  intro A e closed
  have arch := actionArchInput g₂ g₃ jin archLaw lattice unif sigma iso hi hi' hp
  have he : e ≫ projection (Fin 3) L = A.variety.hom := (actionArchCommon g₂ g₃).2.1
  have image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) :=
    (vectorCubicClosed _ _).2.2.1
  have produce := (actionArchCommon g₂ g₃).2.2
  have generated := produce cl arch
  unfold n6UniformWithHall
  refine Exists.imp (fun φ₀ mapData => ?_) generated
  have inj₀ := mapData.1
  have sur := mapData.2.1
  have compat₀ := mapData.2.2.1
  refine ⟨inj₀,sur,compat₀,?_⟩
  refine Exists.imp (fun E extData => ?_) mapData.2.2.2
  have degE := extData.2.1
  have hmodel := extData.2.2.1
  refine ⟨extData.1,degE,hmodel,?_⟩
  refine Exists.imp (fun t ht => ?_) extData.2.2.2
  refine Exists.imp (fun c hcoef => ?_) ht
  refine Exists.imp (fun k hk => ?_) hcoef
  have hs := hk.1
  have hc := hk.2.1
  obtain ⟨family,analyticFamily,hall⟩ := n6Family (E:=E) (e:=e) (s:=t) he degE c k hc
    hk.2.2.1 g₂ g₃ image arch
  refine ⟨hs,hc,hk.2.2.1,⟨family,analyticFamily,hall⟩,?_⟩
  letI := markedArchElliptic g₂ g₃
  refine Exists.imp (fun data analytic => ?_) hk.2.2.2.2
  have injΛ := analytic.1
  refine ⟨injΛ,?_⟩
  refine Exists.imp (fun period hper => ?_) analytic.2
  have lat := hper.1
  have horient := hper.2.1
  have hX := hper.2.2.1
  have hζ := hper.2.2.2.1
  have projV := hper.2.2.2.2.1
  refine ⟨lat,horient,hX,hζ,projV,?_⟩
  refine Exists.imp (fun u hu => ?_) hper.2.2.2.2.2
  have rep := hu.1
  refine ⟨rep,?_⟩
  intro proj
  have affine := hu.2.1
  have zeros := hu.2.2.1
  refine ⟨affine,zeros,hu.2.2.2.1,hu.2.2.2.2.1,?_⟩
  refine Exists.imp (fun lg hlg => ?_) hu.2.2.2.2.2
  refine Exists.imp (fun extn hσ => ?_) hlg
  have law := hσ.1
  have realize := hσ.2
  refine ⟨law,realize,?_⟩
  intro points ind rational place _ _ order hr₀ pic nx₀ ny₀ dlmf compact hI K _ _ _ _ _ τK D _ uniform descent complement inverse lower
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨Col.scalar⟩
  have lines := actionPicLines (C:=A) e g₂ g₃ he image u rep pic
  have torusLaw := Q484.JointCrystal.WindowTorus.law L
  apply rankStopToriReduced_of_resultN6 E e t (c k) g₂ g₃ prime Cp φ₀ sur points data injΛ u proj lg d order τK D
    he ⟨_,rfl⟩ ⟨_,rfl⟩ rational image uniform descent complement inverse lower hd
  let M := WeierstrassCurve.map D₀ (Int.castRingHom L)
  obtain ⟨ell,_,i₁,i₂,i₃,i₄,i₆,eq₂,eq₃⟩ := rankStopActualIntegral D₀ hD L
  letI : M.IsElliptic := ell
  obtain ⟨h,hh,norm,hpair⟩ := chainOmegaHeightPair K (fun _ => M) (fun _ => g₂) (fun _ => g₃)
    (fun _ => eq₂) (fun _ => eq₃)
  obtain ⟨H,h₀,parallelogram,diff⟩ := hpair false
  let i := Classical.arbitrary I
  have horigin : addOrderOf (points i) = 0 := by
    simpa only [one_smul] using markedIndependentOrder ind i 1 one_ne_zero
  let idx := (Fintype.equivFin (Col I (PairIndex I))).symm
  exact rankStopActualToriN6 E e he t hs k (c k) hc _ hmodel g₂ g₃ prime Cp
    _ M i₁ i₂ i₃ i₄ i₆ eq₂ eq₃ h hh norm H parallelogram h₀ diff (algebraMap L K) rfl
    extn φ₀ inj₀ sur points ind data u rep period lat degE family proj rfl affine zeros lg law realize
    place d order hr₀ idx injΛ projV (points i) horigin compat₀ torusLaw lines
    nx₀ ny₀ hζ hX horient dlmf compact hI τK D (vectorCubicClosed _ _).2.2.1

#print axioms n6ActualWithHall
end Q484.HeightFull




