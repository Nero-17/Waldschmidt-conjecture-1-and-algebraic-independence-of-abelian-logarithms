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
local instance torEndPrimeN6 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
attribute [local instance] Q484.JointCrystal.WindowTorus.group
variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes) (hW : W.Δ ≠ 0)
local notation "g₂W" => (algebraMap ℚ L ((W.c₄ : ℚ)/12))
local notation "g₃W" => (algebraMap ℚ L ((W.c₆ : ℚ)/216))
local notation "SW" => (markedShort g₂W g₃W)

def RankStopWaveFinishTorEndN6
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (U : Set (bernardiFibre W p)) (V : Set ℚ_[p.val]) (R : PowerSeries ℚ)
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (sec : ∀ i, standardObject A e i ⟶ E.total) (scalar : L)
    (data : MarkedArchClassical E e sec scalar g₂W)
    (φ₀ : A.points →+ (SW).Point) (sur : Function.Surjective φ₀)
    (injΛ : Function.Injective data.Λ)
    [(SW).IsElliptic] [(((SW).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((SW).baseChange L).baseChange ℂ).Point)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂W) (algebraMap L ℂ g₃W)).Point)
    (lg : (SW).Point → ℂ)
    (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[p.val] Cp]
    {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K]
    (τK : K →ₐ[L] ℂ) (D : IntermediateField L K) [FiniteDimensional L D]
    (threshold : ℕ) : Prop :=
    let f := rankFrameImage W hW L
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    let short := R₀ + PowerSeries.C ((W.b₂ : ℚ_[p.val])/12)
    (∀ m : ℕ, 2 ≤ m → threshold ∣ m →
      (∀ i, ‖(rankStopSectionZ W (fun j => m • P j) i : ℚ_[p.val])‖ ≤ ((p.val:ℝ)^25)⁻¹) →
      (∀ i, rankStopSectionZ W (fun j => m • P j) i ≠ 0) →
      (∀ a ∈ AddSubgroup.closure (Set.range P),
        bernardiActualPoint W p.val (m • a) ∈ U ∧ q (m • a) ∈ V) →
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
      let t := fun x => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q x) -
        1 / (par x : ℚ_[p.val])
      ∀ S Δ : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS pts par j) →
      (∀ j, (Δ j : ℚ) = orbitDRatio pts den j) →
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) ≠ 0) →
      (∀ j, orbitΘ pts q σ j ≠ 0) →
      (∀ j, ‖orbitTq pts q t j‖ ≤ twistRadius p.val) →
      (∀ j, ‖((Δ j : ℚ) : ℚ_[p.val]) / orbitΘ pts q σ j‖ = 1) →
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) * ((Δ j : ℚ) : ℚ_[p.val]) =
        ((orbitSmallS pts par j * orbitDRatio pts den j : ℚ) : ℚ_[p.val])) →
      (∀ j, ‖rank63Frame W p.val R₀ l q P m (.inl j)‖ ≤ ((p.val:ℝ)^39)⁻¹) →
      let Ω := twistPeriods data.Λ data.quasi
      let x := rank63Frame W p.val R₀ l q P m
      ∀ [Nonempty (MarkParam I (PairIndex I))],
      ∀ f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ, f ≠ 0 → aeval (projectMarks x) f = 0 →
      ∀ a : MarkIndex I (PairIndex I) → ℤ, aeval (fun i => (a i : ℂ)) f ≠ 0 →
      ∀ r : ℕ, 0 < r → ∀ c : (Fin (2*r) → Col I (PairIndex I)) → ℚ,
      let Φ := continuousRationalFunctional ℂ c
      (∀ y, Φ (markedSample r Ω.adjugate y) = Ω.adjugate.det ^ r * aeval y f) →
      rankStopToriReducedN6 E e sec scalar g₂W g₃W p.val Cp φ₀ sur (fun i => rankFrameImage W hW L (m • P i))
        data injΛ u proj lg (Fintype.card (Col I (PairIndex I))) r τK D →
      RankStopWaveResult Ω p.val r f a x)

end Q484.HeightFull




