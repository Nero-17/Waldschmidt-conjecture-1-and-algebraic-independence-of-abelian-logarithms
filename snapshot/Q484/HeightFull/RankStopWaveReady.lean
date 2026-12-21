import Q484.HeightFull.RankStopWaveSection
import Q484.HeightFull.RankStopSectionLayerReady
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
local instance actualWaveReadyLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) actualWaveReadyDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance torReadyPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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

open Q484.MovingCompare
local notation "Wp" => WeierstrassCurve.map W (Int.castRingHom ℚ_[p.val])
open MvPolynomial
local instance actualWaveReadyIndexFinite : ∀ i, Fintype ((Labels (upperMarks (I:=I)) ∘ (psiAxisEquiv I).symm) i) :=
  fun i => modeLabelsFintype ((psiAxisEquiv I).symm i)
def RankStopWaveReady
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
    (embK : K →+* Cp) : Prop :=
    letI : (SW).IsElliptic := rankShortField W hW L
      ∀ {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e],
      ∀ heEmb : e ≫ projection (Fin 3) L = A.variety.hom,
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
      LinearIndependent ℤ P →
      ∀ φ₀ : A.points →+ (markedShort g₂W g₃W).Point,
      Function.Injective φ₀ → ∀ sur : Function.Surjective (fun x : A.points => φ₀ x),
      (∀ z x y h, φ₀ z = .some x y h →
        ∃ hy : (markedSelfEquiv A.variety z).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U L 2,
          pivotRatios e 2 (markedSelfEquiv A.variety z) hy = ![x,y,1]) →
      ∀ E : VectorExtension A, E.universal → ∀ degE : E.degree = 1,
      ∀ affineModel : VectorAffineModel (A:=A) e ![0,0,0,((markedShort g₂W g₃W)).a₄,((markedShort g₂W g₃W)).a₆],
      ∀ (t : ∀ k, standardObject A e k ⟶ E.total) (c : Fin E.degree → L) (k : Fin E.degree),
        ∀ hs : (∀ i, t i ≫ E.projection = standardMap A e i), ∀ hc : c k ≠ 0,
        VectorArchReadout e E t c k →
        Nonempty (∀ σ : L →+* ℂ, letI : Algebra L ℂ := σ.toAlgebra; MarkedArchClassical E e t (c k) g₂W) →
        letI := markedArchElliptic g₂W g₃W;
        ∀ data : MarkedArchClassical E e t (c k) g₂W,
      ∀ injΛ : Function.Injective (fun x => data.Λ x),
      ∀ period : PeriodPair, (∀ z, data.S z = 0 ↔ z ∈ period.lattice) →
      0 < (data.periods.a / data.periods.b).im →
      data.X = FW.wp data.periods →
      ∀ hζ : (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z),
      (∀ z w, E.project _ (data.expV (z,w)) = data.projC z) →
    ∀ u : A.pointsOver ℂ ≃+ (((markedShort g₂W g₃W).baseChange L).baseChange ℂ).Point,
    (∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂W g₃W).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂W g₃W).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j) →
    ∀ proj : ℂ →+ (markedShort (algebraMap L ℂ g₂W) (algebraMap L ℂ g₃W)).Point,
    proj = (markedTransport (markedComplexCurve (F:=L) g₂W g₃W)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC) →
    ∀ affine : (∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h),
    ∀ zeros : (∀ z, data.S z = 0 ↔ proj z = 0),
    (∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z) → Function.Surjective proj →
    ∀ (lg : (markedShort g₂W g₃W).Point → ℂ) (extn : SigmaExtension (markedShort g₂W g₃W).Point L),
      ∀ law : (∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂W g₃W a),
      (∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
        sigmaMultiply data.S (lg a) (lg b) (lg c)) →
    ∀ hΩmat : (twistPeriods data.Λ data.quasi).det = twistTau,
    DlmfZetaPrime → FW.RainerCompact data.periods →

    let f := rankFrameImage W hW L
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    let short := R₀ + PowerSeries.C ((W.b₂ : ℚ_[p.val])/12)
    letI : (Wp).IsElliptic := by
      constructor
      simp only [WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
      exact_mod_cast hW
    ∀ (W₁ T₁ : PowerSeries ℚ_[p.val]) (log : (Wp).toAffine.Point →+ ℚ_[p.val]),
      LongWEquation Wp W₁ →
      PowerSeries.derivative (PowerSeries.X*T₁) =
        PowerSeries.subst (PowerSeries.X*T₁) (longField Wp W₁) →
      Continuous log → log.comp (bernardiActualPoint W p.val) = q →
      (∀ z : ℚ_[p.val], ‖z‖ ≤ ((p.val:ℝ)^6)⁻¹ → log (longGroupPoint Wp W₁ T₁ z) = z) →
    ∀ m : ℕ, 0 < m →
      (∀ X₀ : (Wp).toAffine.Point, ‖log (m • X₀)‖ ≤ ((p.val:ℝ)^10)⁻¹ ∧
        m • X₀ = longGroupPoint Wp W₁ T₁ (log (m • X₀))) →
      (∀ i, (markedOrbitS (W.map (Int.castRingHom ℚ)) (m • P i) : ℚ_[p.val]) =
        -2 * longShortX Wp W₁ T₁ (q (m • P i)) / longShortY Wp W₁ T₁ (q (m • P i))) →
      (∀ i, ‖(rankStopSectionZ W (fun j => m • P j) i : ℚ_[p.val])‖ ≤ ((p.val:ℝ)^25)⁻¹) →
      (∀ i, rankStopSectionZ W (fun j => m • P j) i ≠ 0) →
      (∀ a ∈ AddSubgroup.closure (Set.range P), m • a ≠ 0 →
        q (m • a) ≠ 0 ∧ bernardiSum short (q (m • a)) ≠ 0 ∧
        cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q (m • a)) =
          (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.derivative (bernardiSeries short)) *
            (q (m • a))^n) / bernardiSum short (q (m • a))) →
      LinearIndependent ℤ (fun i => f (m • P i)) →
      (∀ i, m • P i ≠ 0) →
      (∀ i, ∃ a b : ℚ, markedX (f (m • P i)) = algebraMap ℚ L a ∧ markedY (f (m • P i)) = algebraMap ℚ L b) →
      ∀ nx : (∀ i, markedX (f (m • P i)) ≠ 0), ∀ ny : (∀ i, markedY (f (m • P i)) ≠ 0),
      let pts := fun i => m • P i
      let par := markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ))
      let den := fun x : (W.map (Int.castRingHom ℚ)).Point => (Nat.sqrt (bernardiX x).den : ℚ)
      let σ := bernardiSum short
      let tm := fun x => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q x) -
        1 / (par x : ℚ_[p.val])
      ∀ S Δ : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS pts par j) →
      (∀ j, (Δ j : ℚ) = orbitDRatio pts den j) →
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) ≠ 0) →
      (∀ j, orbitΘ pts q σ j ≠ 0) →
      (∀ j, ‖orbitTq pts q tm j‖ ≤ twistRadius p.val) →
      (∀ j, ‖((Δ j : ℚ) : ℚ_[p.val]) / orbitΘ pts q σ j‖ = 1) →
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) * ((Δ j : ℚ) : ℚ_[p.val]) =
        ((orbitSmallS pts par j * orbitDRatio pts den j : ℚ) : ℚ_[p.val])) →
      (∀ j, ‖rank63Frame W p.val R₀ l q P m (.inl j)‖ ≤ ((p.val:ℝ)^39)⁻¹) →
      let Ω := twistPeriods data.Λ data.quasi
      let x := rank63Frame W p.val R₀ l q P m
      ∀ [Nonempty (MarkParam I (PairIndex I))],
      ∀ f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
      ∀ a : MarkIndex I (PairIndex I) → ℤ, ∀ hne : aeval (fun i => (a i : ℂ)) f ≠ 0,
      ∀ r : ℕ, ∀ hr : 0 < r, ∀ hα : 0 < Q484.MovingCompare.exponent (Fintype.card (Col I (PairIndex I))) (2*r), ∀ coeff : (Fin (2*r) → Col I (PairIndex I)) → ℚ,
      let Φ := continuousRationalFunctional ℂ coeff
      ∀ hread : (∀ y, Φ (markedSample r Ω.adjugate y) = Ω.adjugate.det ^ r * aeval y f),
    let points := fun i => rankFrameImage W hW L (m • P i)
    let P := fun (_i : I) (j : Ku _i) => (Function.surjInv sur (points j.val) : A.points)
    ∀ (torus : PairIndex I → Over (Spec (.of L))) (_ : ∀ j, GrpObj (torus j))
      (_ : ∀ j, IsCommMonObj (torus j)) (torBase : ∀ j, torus j ⟶ A.variety)
      (_ : ∀ j, IsMonHom (torBase j))
      (polarData : ∀ (i : I) (j : Ku i), ActionPolarSource (torBase (labelPair i j)) e (-g₃W/4) (P i j))
      (G₀ : Over (Spec (.of L))) (_ : GrpObj G₀) (_ : IsCommMonObj G₀)
      (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety)) (v₀ : G₀ ⟶ (∏ᶜ torus))
      (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow torBase))
      (_ : ∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)) (_ : ∀ j, IsMonHom (v₀ ≫ Pi.π torus j))
      (_ : LocallyOfFiniteType G₀.hom),
    ∀ models : ∀ (i : I) (j : Ku i), ActionMilneModel (torBase (labelPair i j)) e (restrictPoints A.variety (fieldPointArrow L ℂ) (P i j)),
      (∀ i j, (models i j).inc = (polarData i j).inc ∧ (models i j).Uₐ = actionPolarU A (P i j)) →
    letI : Algebra K ℂ := τK.toRingHom.toAlgebra
    letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
    ∀ identify : A.pointsOver K ≃+ ((markedShort g₂W g₃W).baseChange K).Point,
      (∀ z x y h, identify z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) →
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂W g₃W)
    let proj₀ := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=ℂ) g₂W g₃W)
    let uni := move.symm.toAddMonoidHom.comp proj₀
    let φ := u.trans (moveL.trans (markedTransport (vectorGridShort (L:=ℂ) g₂W g₃W)).symm)
    let mark := fun i j => restrictPoints A.variety (fieldPointArrow L ℂ) (P i j)
    let pc := fun i j => mapFieldPoints (L := ℂ) (torBase (labelPair i j))
    ∀ (logF : ((markedShort g₂W g₃W).baseChange ℂ).Point → ℂ)
      (DF : SigmaExtension ((markedShort g₂W g₃W).baseChange ℂ).Point ℂ),
      (∀ a, uni (logF a) = complexPointEmbedding (markedShort g₂W g₃W) ℂ a) →
      (∀ a b d, algebraMap ℂ ℂ ((DF.μ a b d).toMul : ℂ) =
        sigmaMultiply data.S (logF a) (logF b) (logF d)) →
      (∀ a, logF (φ (restrictPoints A.variety (fieldPointArrow L ℂ) a)) = lg (φ₀ a)) →
      (∀ a, φ (data.projC (logF a)) = a) →
    ∀ (κ : ∀ i j, (pc i j).ker ≃+ Additive ℂˣ)
      (sF : ∀ i j, A.pointsOver ℂ → schemePoints (torus (labelPair i j)) (Over.mk (fieldSpecMap L ℂ)))
      (hsF : ∀ i j a, pc i j (sF i j a) = a),
      ∀ (hi : ∀ i j a, ((κ i j).symm a).val.toMul = IntegralTorus.unitPoint L ℂ Unit (fun _ => a) ≫ (models i j).inc)
      (hμ : ∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change pc i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j))),
      (∀ i j b, b ≠ 0 → b ≠ -mark i j →
        ∃ v : Over.mk (fieldSpecMap L ℂ) ⟶ vectorOpen A (models i j).Uₐ,
          v ≫ vectorOpenMap A (models i j).Uₐ = b.toMul ∧
          v ≫ actionMilneSection (models i j) = (sF i j b).toMul) →
    let qMark := fun j : PairIndex I => φ (mark j.val.1 ⟨j.val.2,j.property⟩)
    let ψ := (markedTransport (vectorGridShort (L:=ℂ) g₂W g₃W)).trans (markedTransport (markedComplexCurve (F:=K) g₂W g₃W)).symm
    let exp := (markedTransport (markedComplexCurve (F:=K) g₂W g₃W)).symm.toAddMonoidHom.comp proj
    let embL := complexPointEmbedding (markedShort g₂W g₃W) K
    let logL := fun a => logF (ψ.symm (embL a))
    let z := fun j : PairIndex I => logL (weierstrassBasePoint (markedShort g₂W g₃W) K (points j.val.2))
    let rMark := fun j : PairIndex I => mark j.val.1 ⟨j.val.2,j.property⟩
    let model := fun j : PairIndex I => models j.val.1 ⟨j.val.2,j.property⟩
    let embed := fun j : PairIndex I => rankArchValueEmbed (L:=K) DF (qMark j) (torBase j)
      (κ j.val.1 ⟨j.val.2,j.property⟩) (sF j.val.1 ⟨j.val.2,j.property⟩)
      (hsF j.val.1 ⟨j.val.2,j.property⟩) φ.toAddMonoidHom (hμ j.val.1 ⟨j.val.2,j.property⟩)
    let baseC := fun j => ψ.toAddMonoidHom.comp (DF.projection (qMark j))
    let value := fun j => DF.rankArchValue data.S logF (qMark j)
    let bad := fun j => rankArchChosenBad identify (rMark j)
    ∀ (hexp : Function.Surjective exp)
      (exactness : ∀ z, exp z = 0 ↔ ∃ k, data.Λ k = z),
    SigmaPeriods data.S data.Λ data.quasi →
    SlopeDisc data.S data.U₀ data.X data.Y data.ζ ⊤ →
    (∀ z, data.S z ≠ 0 → ∃ h, exp z = Point.some (data.X z) (data.Y z/2) h) →
    (∀ z, data.S z = 0 ↔ exp z = 0) →
    (∀ z : ℂ, ∃ a b : ℝ, z = a * data.Λ (1,0) + b * data.Λ (0,1)) →
    (∀ a, exp (logL a) = embL a) →
    (∀ a, logL (weierstrassBasePoint (markedShort g₂W g₃W) K a) = lg a) →
    (∀ j, Function.Surjective (baseC j)) →
    (∀ j y, baseC j (embed j y) = embL (identify (mapFieldPoints (torBase j) y))) →
    (∀ j, value j 0 0 = 1) →
    (∀ j y w, exp w = baseC j y → value j y w ≠ 0) →
    (∀ j y w, exp w = baseC j y →
      ∀ a, value j y (w + data.Λ a) = value j y w * Complex.exp (-(data.quasi a * z j))) →
    (∀ j (a : Additive Kˣ), value j (embed j (Additive.ofMul (unitPoint L K Unit (fun _ => a) ≫ (model j).inc))) 0 =
      algebraMap K ℂ (a.toMul : K)) →
    (∀ (_ : PairIndex I) (_ : ℂ), Differentiable ℂ (fun _ : ℂ => (1 : ℂ))) →
    (∀ j y x v w, exp v = baseC j y → exp w = baseC j x →
      value j (y+x) (v+w) = value j y v * value j x w * 1) →
    (∀ j, (bad j).Finite) →
    (∀ j a, a ∉ bad j → ∃ u : Over.mk (fieldSpecMap L K) ⟶ vectorOpen A (model j).Uₐ,
      identify (Additive.ofMul (u ≫ vectorOpenMap A (model j).Uₐ)) = a) →
    (∀ j (u : Over.mk (fieldSpecMap L K) ⟶ vectorOpen A (model j).Uₐ) w,
      identify (Additive.ofMul (u ≫ vectorOpenMap A (model j).Uₐ)) ∉ bad j →
      exp w = embL (identify (Additive.ofMul (u ≫ vectorOpenMap A (model j).Uₐ))) →
      value j (embed j (Additive.ofMul (u ≫ actionMilneSection (model j)))) w = sigmaInverse data.S w (z j)) →
    let incl := fun j => (model j).inc
    ∀ (b : ℕ) (hb : 0 < b), b = 100*(Fintype.card (Col I (PairIndex I)))^(2*r)*(2*r) → ∀ coord : ∀ j, fieldRows (torus j) K → K,
      (∀ j (x : fieldRows (torus j) K) (t : Kˣ),
        coord j (x + Additive.ofMul (unitPoint L K Unit (fun _ => Additive.ofMul t) ≫ incl j)) =
          coord j x * (t : K)) →
      (∀ j (w : Over.mk (fieldSpecMap L K) ⟶ vectorOpen A (model j).Uₐ),
        w ≫ vectorOpenMap A (model j).Uₐ = fieldPointArrow L K ≫
          (Function.surjInv sur (points j.val.1) : A.points).toMul →
        coord j (Additive.ofMul (w ≫ actionMilneSection (model j))) =
          algebraMap L K (orbitUnitCast L (S j) : L)) →
    let z₀ := rankStopSectionZ W pts
    let chart := data.markedLogChart hζ proj lg law (fun i (j : upperMarks i) => points j.val)
      affine zeros (fun _ j => nx j.val) (fun _ j => ny j.val)
    let t₀ := algebraMap ℚ L ∘ rankStopSectionY W pts
    ∀ imag : L, algebraMap L ℂ imag = Complex.I →
      let extra := Fintype.card (CurveBoxBlock I) + 15 * ∑ i, Fintype.card (upperMarks (I:=I) i)
      rankStopSectionLayerReady W data (markedShort g₂W g₃W) exp hexp injΛ exactness G₀
      torBase u₀ v₀ identify points incl logL embed value r embK (algebraMap ℚ_[p.val] Cp)
      (fun j => ((S j : ℚ) : ℚ_[p.val])) (fun j => ((Δ j : ℚ) : ℚ_[p.val]))
      (orbitΘ pts q σ) (orbitTq pts q tm) coord
      2 0 x τK k hc hs chart z₀ heEmb
      ![0,0,0,((markedShort g₂W g₃W)).a₄,((markedShort g₂W g₃W)).a₆] affineModel t₀ imag extra

theorem rankStopWaveReadyApply
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
      (D : IntermediateField L K) [FiniteDimensional L D]
    (embK : K →+* Cp)
    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (hI : ∃ y : L, y^2 = -1)
    (run : RankStopWaveReady W p hW P Cp τK embK) :
    RankStopWaveSection W p hW P Cp τK D embK fw hI := by
  letI : (SW).IsElliptic := rankShortField W hW L
  letI := markedArchElliptic g₂W g₃W
  intro A e closed heEmb image input R d q l h eq hl hn free φ₀ inj sur compat E univ deg model
    t c k hs hc read family data injΛ period lat hor wp hζ projV u rep proj projEq affine zeros
    exactness sj lg extn law realize hΩmat dlmf compact f R₀ short W₁ T₁ log hw hflow hcont same inv
    m hm deep hsP zs zn chi ind nz rat nx ny pts par den σ tm S Δ hS hD hs0 hθ htq hunit hcast
    hx Ω x inst₀ poly hp hz a ha r hr ha₁ coeff Φ hread points marks
    torus grp comm torBase mon polarData G₀ grp₀ comm₀ u₀ v₀ sq hu hv fin models hmodels
  letI : Algebra K ℂ := τK.toRingHom.toAlgebra
  letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
  intro identify hident moveL proj₀ move uni φ mark pc logF DF ulog hDF logeq hzero
    κ sF hsF hi hμ hsec qMark ψ exp embL logL z rMark mdel embed baseC value bad
    hexp expexact periods slope ptsExp zerosExp span lift lgLift baseSur emble val0 valnz
    valmov ax diff valmul finite badopen badsec incl b hb bEq coord hc₀ hc₁ z₀ chart t₀ b₀ a₂ α₁ imag himag extra c₀ hbudget
  refine rankStopSectionLayerReadyActual W data (markedShort g₂W g₃W) exp hexp injΛ expexact G₀
    torBase u₀ v₀ sq identify points incl logL embed value r b D embK (algebraMap ℚ_[p.val] Cp)
    (fun j => ((S j : ℚ) : ℚ_[p.val])) (fun j => ((Δ j : ℚ) : ℚ_[p.val]))
    (orbitΘ pts q σ) (orbitTq pts q tm) coord
    hb 2 le_rfl 0 poly a x τK k deg hc hs hζ hΩmat fw hI
    hr c₀ b₀ 1 α₁ ha₁ zero_le_one 2 (a₂+1+1+4) (by omega) (a₂+1+1) le_rfl (by decide)
    chart coeff ha hread (by omega) (by omega) le_rfl
    (Labels (upperMarks (I:=I)) ∘ (psiAxisEquiv I).symm) (windowPsiLabels I) z₀ heEmb
    ![0,0,0,((markedShort g₂W g₃W)).a₄,((markedShort g₂W g₃W)).a₆] model t₀ imag extra rfl ax ?_
  exact run (A:=A) e heEmb image input R d q l h eq hl hn free φ₀ inj sur compat E univ deg model
    t c k hs hc read family data injΛ period lat hor wp hζ projV u rep proj projEq affine zeros
    exactness sj lg extn law realize hΩmat dlmf compact W₁ T₁ log hw hflow hcont same inv
    m hm deep hsP zs zn chi ind nz rat nx ny S Δ hS hD hs0 hθ htq hunit hcast
    hx poly hp hz a ha r hr ha₁ coeff hread
    torus grp comm torBase mon polarData G₀ grp₀ comm₀ u₀ v₀ sq hu hv fin models hmodels
    identify hident logF DF ulog hDF logeq hzero κ sF hsF hi hμ hsec
    hexp expexact periods slope ptsExp zerosExp span lift lgLift baseSur emble val0 valnz
    valmov ax diff valmul finite badopen badsec b hb bEq coord hc₀ hc₁ imag himag
#print axioms rankStopWaveReadyApply
end Q484.HeightFull
