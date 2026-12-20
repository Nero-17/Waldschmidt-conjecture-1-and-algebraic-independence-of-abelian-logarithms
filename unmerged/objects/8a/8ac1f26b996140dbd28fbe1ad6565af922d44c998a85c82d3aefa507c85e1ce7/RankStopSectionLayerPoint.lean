import Q484.HeightFull.RankStopSectionLayerSite
import Q484.HeightFull.RankStopSectionSiteActual
open Q484.JointCrystal
open IsDedekindDomain
open Q484.HeightGrid.Direct Q484.Signed Q484.Main Q484.Readout Q484.Crystal
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Height.IntegralTorus Q484.Main Q484.Signed Q484.Scales Q484.Division IntermediateField
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

open Q484.CompareFull Q484.TraceComplex Q484.OnePlaceFull Q484.QuantTheta Q484.MovingCompare Q484.General Q484.Perimeter Q484.TraceNext Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.Tensor Q484.Spectral Q484.Smooth Q484.Corners Q484.Compression
attribute [local instance] weierstrassKernelAction weierstrassKernelUnits cartierFact

open Q484.CompareFull.Split Q484.HeightFull Q484.AddChange Q484.AddSection Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection Q484.Height.ComplexFactor
open Q484.HeightDisk Q484.Arch Q484.ReceivingFull Q484.PositiveSection Q484.ChartPhysical Q484.FourierCut Q484.Local Q484.NodeVary Q484.QuantTheta Q484.Signed.Direct Q484.HeightGrid.Direct
attribute [local instance] sectionAlgebra
set_option maxRecDepth 16384
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 8192
variable {I : Type} [LinearOrder I] [Fintype I]
local instance sectionLayerPointActualFin : ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
open Q484.Perimeter Q484.Spectral Q484.Tensor
local instance sectionLayerPointIndexFinite : ∀ i, Fintype ((Labels (upperMarks (I:=I)) ∘ (psiAxisEquiv I).symm) i) := fun i => modeLabelsFintype ((psiAxisEquiv I).symm i)
 theorem rankStopSectionLayerPoint  {K L : Type}
  [Field K] [NumberField K] [DecidableEq K] [Field L] [CharZero L] [Algebra K L] 
   [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [Algebra K ℂ] {Ab : AbelianVariety K} {Ext : VectorExtension Ab}
  {emb : Ab.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion emb]
  {sec : ∀ i, standardObject Ab emb i ⟶ Ext.total} {coef : K}
  (D : WeierstrassCurve.Affine ℤ)
  (data : MarkedArchClassical Ext emb sec coef (algebraMap ℚ K ((D.c₄ : ℚ)/12)))
  (W : WeierstrassCurve.Affine K) [W.IsElliptic]
  (exp : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
  (hexp : Function.Surjective exp) (hinj : Function.Injective data.Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, data.Λ z = v)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]

 {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp]
    {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ Ab.variety)
    (arrow : G ⟶ (∏ᶜ fun _ : I => Ab.variety)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I Ab.variety) (fibreTupleArrow f))
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)] [∀ k, IsMonHom (arrow ≫ Pi.π (fun _ : I => Ab.variety) k)]
    [∀ j, IsMonHom (v ≫ Pi.π S j)]
    (identify : schemePoints Ab.variety (Over.mk (fieldSpecMap K L)) ≃+ (Point (W.baseChange L)))
    (P : I → W.Point)
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    
    (log : Point (W.baseChange L) → ℂ)
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (S j) L →+ Cplx j)
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (r₀ b : ℕ)
    [Algebra.IsAlgebraic K L] [IsGalois K L]
    [LocallyOfFiniteType G.hom] [LocallyOfFiniteType Ab.variety.hom]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    (embL : L →+* Cp) (localMap : ℚ_[p] →+* Cp)
    (smallS dRatio Θ tq : PairIndex I → ℚ_[p])
    (coord : ∀ j, fieldRows (S j) L → L)
    (hb : 0 < b) (mult : ℕ) (hm : 2 ≤ mult) (a : PairIndex I → ℤ)
    (poly : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (choice : MarkIndex I (PairIndex I) → ℤ)
    (x : MarkParam I (PairIndex I) → ℚ_[p])

    [Nonempty I] (τ : L →ₐ[K] ℂ)
    (axisId : Fin Ext.degree) (degE : Ext.degree = 1) (hc : coef ≠ 0)
    (hs : ∀ i, sec i ≫ Ext.projection = standardMap Ab emb i)
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (hΩmat : (twistPeriods data.Λ data.quasi).det = twistTau)
    (fw : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (hI : ∃ y : K, y^2 = -1)
    (hr : 0 < r₀) (c b₀ : ℕ) (A₀ α₁ : ℝ) (ha₁' : 0 < α₁) (hA : 0 ≤ A₀)
    (p₁ u₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₂ : ℕ) (ha₁ : (a₂+1+1)+4 ≤ u₀)
    (hp : 1 ≤ p₁) 

    (coeff : (Fin (2*r₀) → Col I (PairIndex I)) → ℚ) (hne : MvPolynomial.aeval (fun j => (choice j : ℂ)) poly ≠ 0)
    (read : ∀ y, continuousRationalFunctional ℂ coeff (markedSample r₀ (twistPeriods data.Λ data.quasi).adjugate y) =
      (twistPeriods data.Λ data.quasi).adjugate.det ^ r₀ * MvPolynomial.aeval y poly)
    [NormedAlgebra ℚ_[p] Cp]

    (hb₀' : 2*r₀+59 ≤ b₀) (ha₀' : b₀+8 ≤ (a₂+1+1))
    (hα : α₁ ≤ exponent (Fintype.card (Col I (PairIndex I))) (2*r₀))

    (z₀ : I → ℚ)
    (heEmb : emb ≫ projection (Fin 3) K = Ab.variety.hom) (coeff₀ : Fin 5 → K)
    (model : VectorAffineModel emb coeff₀) (imag : K)

    (hD : D.Δ ≠ 0) (pts : I → (D.map (Int.castRingHom ℚ)).Point)
    (free : LinearIndependent ℤ pts) (m : ℕ) (hm' : 0 < m)
    (himag : algebraMap K ℂ imag = Complex.I) :
    let g₂ := algebraMap ℚ K ((D.c₄ : ℚ)/12)
    let g₃ := algebraMap ℚ K ((D.c₆ : ℚ)/216)
    let M := fun (i : I) (j : upperMarks i) => rankFrameImage D hD K (m • pts j.val)
    ∀ (proj : ℂ →+ (markedShort (algebraMap K ℂ g₂) (algebraMap K ℂ g₃)).Point)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, proj (lg a) = markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (affine : ∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ proj z = 0)
    (nx : ∀ i j, markedX (M i j) ≠ 0) (ny : ∀ i j, markedY (M i j) ≠ 0),
    let chart := data.markedLogChart hζ proj lg law M affine zeros nx ny

    let t := algebraMap ℚ K ∘ rankStopSectionY D (fun i => m • pts i)
    let extra := Fintype.card (CurveBoxBlock I) + 15 * ∑ i, Fintype.card (upperMarks (I:=I) i)
    let place := markedPlace (embL.comp (algebraMap K L))
    letI : place.IsMaximal := (rankStopActualPlace p (embL.comp (algebraMap K L))).1
    letI : place.LiesOver (Ideal.span {(p : ℤ)}) := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.1
    letI := (rankStopActualPlace p (embL.comp (algebraMap K L))).2.2
    rankStopSectionJointSpec p place data mult (Fintype.equivFin (Col I (PairIndex I))).symm chart exp t imag
      (2*r₀*(labelExponent I+2)+1) b₀ a₂ 1 r₀ 1 extra c →
    rankStopSectionLayerSite D data W exp hexp hinj exactness G f arrow v sq identify P incl log embed value r₀ b ground
      embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ axisId degE hc hs hζ hΩmat fw hI
      hr c b₀ A₀ α₁ ha₁' hA p₁ u₀ hu₀ (a₂+1+1) ha₁ hp chart coeff hne read hb₀' ha₀' hα (Labels (upperMarks (I:=I)) ∘ (psiAxisEquiv I).symm) (windowPsiLabels I) z₀ heEmb coeff₀ model t imag 1 extra →
    rankStopSectionPointInputs D data W exp hexp hinj exactness G f arrow v sq identify P incl log embed value r₀ b ground
      embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ axisId degE hc hs hζ hΩmat fw hI
      hr c b₀ A₀ α₁ ha₁' hA p₁ u₀ hu₀ (a₂+1+1) ha₁ hp chart coeff hne read hb₀' ha₀' hα (Labels (upperMarks (I:=I)) ∘ (psiAxisEquiv I).symm) (windowPsiLabels I) z₀ := by

  intro g₂ g₃ M proj lg law affine zeros nx ny chart t extra place spec run
  refine rankStopSectionSiteActual D data W exp hexp hinj exactness G f arrow v sq identify P incl log embed value r₀ b ground
    embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ axisId degE hc hs hζ hΩmat fw hI
    hr c b₀ A₀ α₁ ha₁' hA p₁ u₀ hu₀ a₂ ha₁ hp chart coeff hne read hb₀' ha₀' hα z₀ heEmb coeff₀ model t imag 1 extra spec ?_
  exact rankStopSectionLayerSiteActual D data W exp hexp hinj exactness G f arrow v sq identify P incl log embed value r₀ b ground
    embL localMap smallS dRatio Θ tq coord hb mult hm a poly choice x τ axisId degE hc hs hζ hΩmat fw hI
    hr c b₀ A₀ α₁ ha₁' hA p₁ u₀ hu₀ (a₂+1+1) ha₁ hp chart coeff hne read hb₀' ha₀' hα
    (Labels (upperMarks (I:=I)) ∘ (psiAxisEquiv I).symm) (windowPsiLabels I) z₀ heEmb coeff₀ model imag 1 extra
    hD pts free m hm' himag rfl (fun i j => (markedChartLog proj lg law M affine zeros nx ny (.inl i) j).2.2.2) run
#print axioms rankStopSectionLayerPoint
end Q484.Height
