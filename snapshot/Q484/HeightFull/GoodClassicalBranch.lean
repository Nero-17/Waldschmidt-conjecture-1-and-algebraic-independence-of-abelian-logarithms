import Q484.HeightFull.GoodClassicalKer
import Q484.HeightComplex.MarkedRainerCompact
import Q484.HeightComplex.MarkedArchLegendre
import Q484.HeightComplex.MarkedDlmfZeta
import Q484.HeightFull.GoodMultipleKer
import Q484.HeightFull.MarkedGroundUnitGood
import Q484.HeightComplex.MarkedRainerCircle
import Q484.HeightFull.GoodGroundUnitKer
import Q484.HeightFull.FixedGroundUnitChoice
import Q484.HeightFull.GoodResidueKer
import Q484.HeightComplex.MarkedRainer
import Q484.HeightComplex.MarkedZetaRegular
import Q484.HeightComplex.MarkedZetaPrincipal
import Q484.HeightComplex.MarkedTaylorUniform
import Q484.HeightComplex.MarkedLaurentRecovery
import Q484.HeightFull.GoodAnalyticKer
import Q484.HeightFull.GoodFixedKer
import Q484.HeightComplex.MarkedCauchyGlobal
import Q484.HeightFull.GoodLogSchemeMarked
import Q484.HeightComplex.MarkedArchAdditionFull
import Q484.HeightComplex.MarkedArchOneVariable
import Q484.HeightFull.FixedMarkedCentral
import Q484.HeightFull.GoodFixedSchemeMarked
import Q484.HeightComplex.MarkedChartPackage
import Q484.HeightFull.MarkedCommonLog
import Q484.HeightFull.GoodSameChosenSchemeMarked
import Q484.HeightFull.GoodGroundSchemeMarked
import Q484.HeightFull.MarkedSectionAnalytic
import Q484.HeightComplex.MarkedSectionAll
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.GoodOpenSchemeMarked
import Q484.HeightFull.MarkedCentralTower
import Q484.HeightComplex.MarkedTorBase
import Q484.HeightFull.MarkedUnitOpenGlobal
import Q484.HeightFull.GoodOriginalSchemeMarked
import Q484.HeightComplex.SchemePeriodBasis
import Q484.HeightComplex.PoleRootBaseDatum
import Q484.HeightComplex.VectorBaseProjection
import Q484.HeightFull.MarkDivisionLabel
import Q484.HeightComplex.MarkedRootUnit
import Q484.HeightComplex.PoleRootGlobalDatum
import Q484.HeightComplex.PoleRootFibre
import Q484.HeightComplex.RawVectorTin
import Q484.HeightFull.GoodSplitSchemeMarked
import Q484.HeightFull.GridSplitValues
open Q484.HeightFull
open Filter
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

open Q484.Local Q484.Crystal Q484.Division NumberField IsDedekindDomain
open ComplexFactor MarkedProjection
open Q484.AddSection Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open WeierstrassCurve.Affine SigmaPeriods
attribute [local instance] sectionAlgebra
set_option autoImplicit false
open Q484.AddGraph
attribute [local instance] fixedSchemeLabFinite
open Q484.HeightFull.MarkedArchClassical
theorem goodClassicalBranch {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {L : Type} [Field L] [NumberField L] (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (d : ℕ) {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (T : ℝ) (e : Fin d ≃ Col I (PairIndex I))
    [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {plane : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion plane]
    {s : ∀ i, standardObject A plane i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E plane s c g₂)
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    {g₃ : L}
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (law : ∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂ g₃ a)
    (points : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ points)
    (nx₀ : ∀ i, markedX (points i) ≠ 0) (ny₀ : ∀ i, markedY (points i) ≠ 0)
    (affine : ∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h)
    (zeros : ∀ z, data.S z = 0 ↔ proj z = 0)

    (exactness : ∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z)
    (logZ logT : I → ℂ)
    {G₀ B₀ : Over (Spec (CommRingCat.of L))}
    [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (T₀ : ∀ i : I, upperMarks i → Over (Spec (CommRingCat.of L))) [∀ i j, GrpObj (T₀ i j)] [∀ i j, IsCommMonObj (T₀ i j)]
    (toBase : ∀ i j, T₀ i j ⟶ B₀) [∀ i j, IsMonHom (toBase i j)]
    (lT : ∀ i j, G₀ ⟶ T₀ i j) [∀ i j, IsMonHom (lT i j)]
    (Rstar : schemePoints G₀ (Over.mk (𝟙 (Spec (.of L)))))
    (incT : ∀ i j, IntegralTorus.schemeTorus L Unit ⟶ T₀ i j)
    (baseMap : I → (G₀ ⟶ B₀))
    [∀ i, IsMonHom (baseMap i)]
    (projT : ∀ i j, lT i j ≫ toBase i j = baseMap i)
    (Op : ∀ i : I, upperMarks i → Over (Spec (CommRingCat.of L))) (incl : ∀ i j, Op i j ⟶ B₀)
    (secT : ∀ i j, Op i j ⟶ T₀ i j)
    (P : ∀ i : I, upperMarks i → schemePoints B₀ (Over.mk (𝟙 (Spec (.of L)))))
    (κK : ∀ i j, (markedGroundMap (toBase i j)).ker ≃+ Additive Lˣ)
    (hiK : ∀ i j a, ((κK i j).symm a).val.toMul = IntegralTorus.unitSections L Unit (fun _ => a) ≫ incT i j)
    (secK : ∀ i j, schemePoints B₀ (Over.mk (𝟙 (Spec (.of L)))) →
      schemePoints (T₀ i j) (Over.mk (𝟙 (Spec (.of L)))))
    (hsK : ∀ i j a, markedGroundMap (toBase i j) (secK i j a) = a)
    (chartK : ∀ i j b, b ≠ 0 → b ≠ P i j → b ≠ -P i j →
      ∃ v : Over.mk (𝟙 (Spec (.of L))) ⟶ Op i j, v ≫ incl i j = b.toMul ∧ v ≫ secT i j = (secK i j b).toMul)
    (φ₀ : schemePoints B₀ (Over.mk (𝟙 (Spec (.of L)))) →+ (markedShort g₂ g₃).Point)
    (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (base : ∀ i, φ₀ (markedGroundMap (baseMap i) Rstar) = points i)
    (n : ℕ) (hn : 2 ≤ n)
    (hX : data.X = FW.wp data.periods)
    (horient : 0 < (data.periods.a / data.periods.b).im)
    (legendre : classicalLegendreRelation)
    (dlmf : DlmfZetaPrime)
    (compact : FW.RainerCompact data.periods)
    (imag : L) (extra : ℕ := 0) :
    let M := fun (i : I) (j : upperMarks i) => points j.val
    let nx := fun (i : I) (j : upperMarks i) => nx₀ j.val
    let ny := fun (i : I) (j : upperMarks i) => ny₀ j.val
    let E₀ := data.markedLogChart hζ proj lg law M affine zeros nx ny
    let Y := marks (fun i j => markedY (M i j))
    ∃ hΩ : (twistPeriods data.Λ data.quasi).det = twistTau,
    ∃ units : ∀ i : I, upperMarks i → Lˣ,
    (∀ i j, ∃ v : Over.mk (𝟙 (Spec (CommRingCat.of L))) ⟶ Op i j,
      v ≫ incl i j = (n • Rstar).toMul ≫ baseMap i ∧
      ((Additive.ofMul ((n • Rstar).toMul ≫ lT i j) : schemePoints (T₀ i j) (Over.mk (𝟙 (Spec (CommRingCat.of L))))) -
        Additive.ofMul (v ≫ secT i j)).toMul =
        IntegralTorus.unitSections L Unit (fun _ => Additive.ofMul (units i j)) ≫ incT i j) ∧
    ∃ (oneVar : ∀ i, FW.OneVariable data.periods (hpPoleMarks E₀ i))
      (hadd : ∀ i, FW.Addition data.periods E₀ i (hpPoleMarks E₀ i)),
    ∀ (central : PairIndex I → ℂ) (hcentral : ∀ i : I, ∀ j : upperMarks i,
        algebraMap L ℂ (units i j : L) * sigmaInverse E₀.S (logZ i) (E₀.q (.inl i) j) =
        Complex.exp (centerExtend central (.inl i) j - logT i * E₀.q (.inl i) j)),
    ∃ (zeroS : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period data.periods k)
      (per : ∀ k, proj (FW.period data.periods k) = 0)
      (ker : ∀ z, proj z = 0 → ∃ k, z = FW.period data.periods k)
      (indep : ∀ i, LinearIndependent ℤ (fun j => proj (E₀.q i j)))
      (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
        -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j))),
    fixedKerSignature q place d hk hδ hδ' T e E₀ data.Λ data.quasi logZ logT (algebraMap L ℂ)
      units central hΩ data.periods oneVar hadd data.h data.eq zeroS proj per ker indep add g₂ Y imag extra := by
  intro M nx ny E₀ Y
  obtain ⟨hΩ,units,hunit,oneVar,hadd,_,_,zeroS,per,ker,indep,add,_⟩ :=
    goodClassicalKer q place d hk hδ hδ' T e data hζ proj lg law points ind nx₀ ny₀ affine zeros
      exactness logZ logT T₀ toBase lT Rstar incT baseMap projT Op incl secT P κK hiK secK hsK chartK
      φ₀ labels base n hn hX horient legendre dlmf compact imag extra
  refine ⟨hΩ,units,hunit,oneVar,hadd,?_⟩
  intro central hcentral
  exact ⟨zeroS,per,ker,indep,add,goodFixedKer q place d hk hδ hδ' T e E₀ data.Λ data.quasi
    logZ logT (algebraMap L ℂ) units central hcentral hΩ data.periods oneVar hadd data.h data.eq
    zeroS proj per ker indep add g₂ Y imag extra⟩
#print axioms goodClassicalBranch
end Q484.Height
