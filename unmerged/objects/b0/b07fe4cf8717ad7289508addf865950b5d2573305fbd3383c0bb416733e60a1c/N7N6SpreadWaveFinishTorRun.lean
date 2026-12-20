import Q484.HeightFull.N7NormalizedFamily
import Q484.HeightFull.RankStopWaveFinishTorCitedBatch
import Q484.HeightFull.RankStopWaveFinishTorFrame
import Q484.MovingCompare.Spaces
import Q484.SingleCrystal.ChainActionArchSigma
import Q484.HeightFull.RankStopWaveFinishTorPic
import Q484.HeightFull.RankStopSigmaOfArch
import Q484.HeightFull.RankStopWaveFinishTorAll
import Q484.HeightFull.RankStopActualCitedPeriod
import Q484.HeightFull.RankStopWaveFinishAll
import Q484.HeightFull.RankStopWaveFinishTorUniform
import Q484.JointCrystal.Entry75LegendreGlobal
import Q484.SingleCrystal.ChainRainerCompact
import Q484.SingleCrystal.ChainSelectDlmf
import Q484.HeightFull.N6SpreadWaveFinishTorApply
import Q484.HeightFull.RankStopActualUniform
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
local instance n7N6SpreadtorRunPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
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
def N7RankStopWaveFinishTorRunN6
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
      (D : IntermediateField L K) [FiniteDimensional L D]
    : Prop :=
    letI : (SW).IsElliptic := rankShortField W hW L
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
      LinearIndependent ℤ P →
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
        N7NormalizedFamily E e t (c k) g₂W →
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
    ∀ proj : ℂ →+ (markedShort (algebraMap L ℂ g₂W) (algebraMap L ℂ g₃W)).Point,
    proj = (markedTransport (markedComplexCurve (F:=L) g₂W g₃W)).toAddMonoidHom.comp
      (u.toAddMonoidHom.comp data.projC) →
    (∀ z, data.S z ≠ 0 → ∃ h, proj z = .some (data.X z) (data.Y z/2) h) →
    (∀ z, data.S z = 0 ↔ proj z = 0) →
    (∀ z, proj z = 0 ↔ ∃ a, data.Λ a = z) → Function.Surjective proj →
    ∀ (lg : (markedShort g₂W g₃W).Point → ℂ) (extn : SigmaExtension (markedShort g₂W g₃W).Point L),
      (∀ a, proj (lg a) = markedMapPoint (algebraMap L ℂ) g₂W g₃W a) →
      (∀ a b c, algebraMap L ℂ ((extn.μ a b c).toMul : L) =
        sigmaMultiply data.S (lg a) (lg b) (lg c)) →
    (twistPeriods data.Λ data.quasi).det = twistTau →
    DlmfZetaPrime → FW.RainerCompact data.periods →

    let f := rankFrameImage W hW L
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    let short := R₀ + PowerSeries.C ((W.b₂ : ℚ_[p.val])/12)
    ∃ threshold : ℕ, 0 < threshold ∧ ∀ m : ℕ, 0 < m → threshold ∣ m →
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
      (∀ i, markedX (f (m • P i)) ≠ 0) → (∀ i, markedY (f (m • P i)) ≠ 0) →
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
      ∀ a : MarkIndex I (PairIndex I) → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
      ∀ r : ℕ, 0 < r → 0 < Q484.MovingCompare.exponent (Fintype.card (Col I (PairIndex I))) (2*r) → ∀ coeff : (Fin (2*r) → Col I (PairIndex I)) → ℚ,
      let Φ := continuousRationalFunctional ℂ coeff
      (∀ y, Φ (markedSample r Ω.adjugate y) = Ω.adjugate.det ^ r * aeval y f) →
      rankStopToriReducedN6 E e t (c k) g₂W g₃W p.val Cp φ₀ sur (fun i => rankFrameImage W hW L (m • P i))
        data injΛ u proj lg (Fintype.card (Col I (PairIndex I))) r τK D →
      RankStopWaveResult Ω p.val r f a x

theorem n7RankStopWaveFinishTorSupplyN6
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
      {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
      (D : IntermediateField L K) [FiniteDimensional L D]
    (free : LinearIndependent ℤ P)
    (run : N7RankStopWaveFinishTorRunN6 W p hW P Cp τK D) :
    letI : (SW).IsElliptic := rankShortField W hW L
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
        N7NormalizedFamily E e t (c k) g₂W →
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
    ∃ threshold : ℕ, 0 < threshold ∧ RankStopWaveFinishTorEndN6 W p hW q P U₀ V R l E e t (c k) data φ₀ sur injΛ u proj lg Cp τK D threshold := by
  intro A e closed heEmb image input R d q l h eq hl hn
  refine ⟨Set.univ,Filter.univ_mem,Set.univ,Filter.univ_mem,?_⟩
  intro φ₀ inj sur compat E univ deg model t c k hs hc read family data injΛ period lat hor wp hζ projV u rep proj affine zeros exactness sj lg extn law realize
  have hΩ := data.chartOmega entry75LegendreGlobal (classicalZetaDerivative_of_dlmf chainSelectDlmf)
    hζ (fun z _ => congrFun wp z) hor
  obtain ⟨threshold,hpos,go⟩ := run (A:=A) e heEmb image input R d q l h eq hl hn free φ₀ inj sur compat E univ deg model t c k hs hc read family data injΛ period lat hor wp hζ projV u rep proj rfl affine zeros exactness sj lg extn law realize hΩ chainSelectDlmf (FW.chainRainerCompact _)
  refine ⟨threshold,hpos,?_⟩
  intro m hm hd zs zn small chi ind nz rat nx ny pts par den σ tm S Δ hS hD hs0 hθ htq hunit hcast hx Ω x inst₀ poly hp hz a ha r hr coeff Φ hread reduced
  have hdpos : 0 < Fintype.card (Col I (PairIndex I)) := Fintype.card_pos_iff.mpr ⟨Col.scalar⟩
  have ha₁ : 0 < Q484.MovingCompare.exponent (Fintype.card (Col I (PairIndex I))) (2*r) := by
    unfold Q484.MovingCompare.exponent
    positivity
  exact go m (by omega) hd zs zn chi ind nz rat nx ny S Δ hS hD hs0 hθ htq hunit hcast hx poly hp hz a ha r hr ha₁ coeff hread reduced

#print axioms n7RankStopWaveFinishTorSupplyN6
end Q484.HeightFull



