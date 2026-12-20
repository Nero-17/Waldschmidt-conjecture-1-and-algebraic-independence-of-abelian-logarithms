import Q484.HeightFull.N6OriginData
import Q484.HeightFull.RankStopActualBostPeriod
import Q484.HeightFull.N6SpreadActualBostPeriod
import Q484.HeightFull.N6SpreadWaveFinishTorPic
import Q484.HeightFull.RankStopSigmaOfArch
import Q484.HeightFull.N6SpreadWaveFinishTorAll
import Q484.HeightFull.RankStopActualCitedPeriod
import Q484.HeightFull.RankStopWaveFinishAll
import Q484.HeightFull.N6SpreadWaveFinishTorUniform
import Q484.JointCrystal.Entry75LegendreGlobal
import Q484.SingleCrystal.ChainRainerCompact
import Q484.SingleCrystal.ChainSelectDlmf
import Q484.HeightFull.N6SpreadWaveFinishTorApply
import Q484.HeightFull.N6SpreadActualUniform
import Q484.HeightFull.N6SpreadToriReduced
import Q484.HeightFull.RankStopWaveFinishGeometry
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

open Q484.HeightDisk Q484.Signed Q484.Stopping Q484.HeightGrid.Direct MvPolynomial
open Q484.HeightFull.MarkedArchClassical
variable [Algebra L ℂ]
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local instance torCitedCorePrimeN6Origin (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
attribute [local instance] Q484.JointCrystal.WindowTorus.group
variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes) (hW : W.Δ ≠ 0)
local notation "g₂W" => (algebraMap ℚ L ((W.c₄ : ℚ)/12))
local notation "g₃W" => (algebraMap ℚ L ((W.c₆ : ℚ)/216))
local notation "SW" => (markedShort g₂W g₃W)

open Q484.Height.MarkedUnit Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData Q484.HeightComplex
open Q484.Curve Q484.Division
open scoped NumberField

open scoped TensorProduct
open Q484.Scales Q484.Mixed Topology
open Q484.JointCrystal
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option synthInstance.maxHeartbeats 350000
theorem rankStopWaveFinishTorCitedCoreN6Origin
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point]
    (addition : rankAdditionSource) (localLog : rankLongSource)
    (lattice : entry75LatticeExistence)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (basis : Module.Basis I ℤ
      ((W.map (Int.castRingHom ℚ)).Point ⧸ Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point))
    (hp : ∀ i, (Submodule.torsion ℤ (W.map (Int.castRingHom ℚ)).Point).mkQ (P i) = basis i)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
    (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p.val : ℤ)})]

    (pic : RankStopPicSource L g₂W g₃W)
    (hI : ∃ y : L, y^2 = -1)
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
      (D : IntermediateField L K) [FiniteDimensional L D]
    (uniform : RankMilneRealUniformization)
    (descent : ActionSubReferences L K)
    (complement : ActionComplement L) (inverse : ActionIsogenyInverse L)
    (lower : ∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R K)

    (curveData : N6OriginData g₂W g₃W)
    (unif : entry75ShortUniformization)
    (archSigma : ActionArchSigma)
    (supply : letI : (SW).IsElliptic := rankShortField W hW L
      ∀ {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e],
      e ≫ projection (Fin 3) L = A.variety.hom →
      Set.range e = ↑(vectorCubicSet (SW).a₄ (SW).a₆) →
      (∀ σ : L →+* ℂ, ∃ P, SignedPointPeriod ((W.map (Int.castRingHom L)).map σ) P) →
      letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
      ∀ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
        (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
        (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
        (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ X in comap (bernardiActualPoint W p.val) (𝓝 0),
        q X = bernardiActualLog W p.val d (bernardiActualPoint W p.val X)) →
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l →
      BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R) (q B))) h →
      ∃ U₀ ∈ 𝓝 (0 : bernardiFibre W p), ∃ V ∈ 𝓝 (0 : ℚ_[p.val]),
      ∀ φ₀ : A.points →+ (markedShort g₂W g₃W).Point,
      Function.Injective φ₀ → ∀ sur : Function.Surjective (fun x : A.points => φ₀ x),
      (∀ z x y h, φ₀ z = .some x y h →
        ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
          pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1]) →
      ∀ E : VectorExtension A, E.universal → E.degree = 1 →
      VectorAffineModel (A:=A) e ![0,0,0,((markedShort g₂W g₃W)).a₄,((markedShort g₂W g₃W)).a₆] →
      ∀ (t : ∀ k, standardObject A e k ⟶ E.total) (c : Fin E.degree → L) (k : Fin E.degree),
        (∀ i, t i ≫ E.projection = standardMap A e i) → c k ≠ 0 →
        VectorArchReadout e E t c k →
        Nonempty (∀ σ : L →+* ℂ, letI : Algebra L ℂ := σ.toAlgebra; MarkedArchClassical E e t (c k) g₂W) →
        letI := markedArchElliptic g₂W g₃W;
        ∀ data : MarkedArchClassical E e t (c k) g₂W,
      ∀ injΛ : Function.Injective (fun x => data.Λ x),
      ∀ period : PeriodPair, (∀ z, data.S z = 0 ↔ z ∈ period.lattice) →
      0 < (data.periods.a / data.periods.b).im →
      data.X = FW.wp data.periods →
      (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) →
      (∀ z w, E.project _ (data.expV (z,w)) = data.projC z) →
    ∀ u : A.pointsOver ℂ ≃+ (((markedShort g₂W g₃W).baseChange L).baseChange ℂ).Point,
    (∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂W g₃W).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂W g₃W).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j) →
    let proj := (markedTransport (markedComplexCurve (F:=L) g₂W g₃W)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC)
    (∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h) →
    (∀ z, data.S z = 0 ↔ proj z = 0) →
    (∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z) → Function.Surjective proj →
    ∀ (lg : (markedShort g₂W g₃W).Point → ℂ) (extn : SigmaExtension (markedShort g₂W g₃W).Point L),
      (∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂W g₃W a) →
      (∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
        sigmaMultiply data.S (lg a) (lg b) (lg c)) →
    ∃ threshold : ℕ, 0 < threshold ∧ RankStopWaveFinishTorEndN6 W p hW q P U₀ V R l E e t (c k) data φ₀ sur injΛ u proj lg Cp τK D threshold) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    ∃ e : ℚ_[p.val] → bernardiFibre W p, Filter.map e (𝓝 0) = 𝓝 0 ∧
    (∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2) ∧
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let norm := BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B)))
      norm h ∧ (∀ h', norm h' → h' = h) ∧
      (∃ L : bernardiFibre W p →+ ℚ_[p.val], Continuous L ∧
        (∀ᶠ u in 𝓝 0, L (e u) = u) ∧ q = L.comp (bernardiActualPoint W p.val)) ∧
      (
      letI grp := rankStandardTopologyGroup W p rfl (addition W p hW)
      letI compact := rankStandardTopologyCompact W p hW
      letI sep := rankStandardTopology W p rfl
      let G := (W.map (Int.castRingHom ℚ)).Point
      let φ := rankFineNatural p.val ((rankFineLimitMap p.val (bernardiFibre W p)).comp (bernardiActualPoint W p.val))
      ∃ B : (ℤ_[p.val] ⊗[ℤ] G) →ₗ[ℤ_[p.val]] (ℤ_[p.val] ⊗[ℤ] G) →ₗ[ℤ_[p.val]] ℚ_[p.val],
        (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
        ∀ x : LinearMap.ker φ, (∀ y : LinearMap.ker φ, B x.val y.val = 0) → x = 0) ∧
      let G := (W.map (Int.castRingHom ℚ)).Point
      ∃ (B : LinearMap.BilinForm ℚ_[p.val] (ℚ_[p.val] ⊗[ℤ] G))
        (linear : (ℚ_[p.val] ⊗[ℤ] G) →ₗ[ℚ_[p.val]] ℚ_[p.val]),
      (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
      (∀ x : G, linear (1 ⊗ₜ[ℤ] x) = q x) ∧
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P i)))
          (fun z : PairIndex I => algebraMap ℚ_[p.val] T
            (heightPolar h (P z.val.1) (P z.val.2)))) ∧
        RankRegulatorStatement F T P q h ∧
        RankSpanStatement (F:=F) (T:=T) P q B linear := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  letI : (SW).IsElliptic := rankShortField W hW L
  obtain ⟨input,g,comm,smooth,connected,actual⟩ :=
    actualBostPicBridge (I:=I) (L:=L) W hW p.val Cp (curveData (rankShortField W hW L)).1 (curveData (rankShortField W hW L)).2 lattice unif archSigma
  let A := vectorCubicAbelianClassical (SW).a₄ (SW).a₆ (vectorCubicConnected _ _)
  let e : A.variety.left ⟶ space (Fin 3) L := vectorCubicEmbedding (SW).a₄ (SW).a₆
  letI : IsClosedImmersion e := (actionArchCommon g₂W g₃W).1
  have heEmb : e ≫ projection (Fin 3) L = A.variety.hom := (actionArchCommon g₂W g₃W).2.1
  have image : Set.range e = ↑(vectorCubicSet (SW).a₄ (SW).a₆) :=
    (vectorCubicClosed _ _).2.2.1
  exact rankStopWaveFinishTorAllN6 W p hW addition localLog lattice (rankStopSigmaOfArch archSigma) P basis hp (A:=A) e Cp place
    (rankStopWaveFinishTorPicN6 (I:=I) (A:=A) (g₂:=g₂W) (g₃:=g₃W) e heEmb image p.val Cp actual pic) hI τK D uniform descent complement inverse lower actual
    (supply (A:=A) e heEmb image input)

#print axioms rankStopWaveFinishTorCitedCoreN6Origin
end Q484.HeightFull





