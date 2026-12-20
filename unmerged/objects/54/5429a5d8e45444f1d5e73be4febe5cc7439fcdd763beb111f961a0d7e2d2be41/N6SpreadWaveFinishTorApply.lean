import Q484.HeightFull.N6SpreadWaveFinishTorEnd
import Q484.HeightFull.RankStopWaveFinishTorMarks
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
local instance torApplyPrimeN6 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
attribute [local instance] Q484.JointCrystal.WindowTorus.group
variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes) (hW : W.Δ ≠ 0)
local notation "g₂W" => (algebraMap ℚ L ((W.c₄ : ℚ)/12))
local notation "g₃W" => (algebraMap ℚ L ((W.c₆ : ℚ)/216))
local notation "SW" => (markedShort g₂W g₃W)

theorem rankStopWaveFinishTorApplyN6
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
    (threshold : ℕ)
    (ht : 0 < threshold)
    (ready : ∀ (points : I → (SW).Point), LinearIndependent ℤ points →
      (∀ i, ∃ a b : ℚ, markedX (points i) = algebraMap ℚ L a ∧ markedY (points i) = algebraMap ℚ L b) →
      (∀ i, markedX (points i) ≠ 0) → (∀ i, markedY (points i) ≠ 0) →
      ∀ r : ℕ, 0 < r →
      rankStopToriReducedN6 E e sec scalar g₂W g₃W p.val Cp φ₀ sur points data injΛ u proj lg
        (Fintype.card (Col I (PairIndex I))) r τK D)
    (endpoint : RankStopWaveFinishTorEndN6 W p hW q P U V R l E e sec scalar data φ₀ sur injΛ u proj lg Cp τK D threshold) :
    RankStopWaveFinishGeometry W p hW q P U V R l data := by
  unfold RankStopWaveFinishGeometry
  intro f R₀ short
  refine ⟨threshold,ht,?_⟩
  intro m hm hd zs zn small chi ind coords pts par den σ t S Δ hs hD hs0 hθ htq hunit hcast hx Ω x inst poly hp hz a ha r hr coeff Φ read
  obtain ⟨nz,rat,nx,ny⟩ := rankStopWaveFinishTorMarks W hW L pts ind coords
  exact endpoint m hm hd zs zn small chi ind nz rat nx ny S Δ hs hD hs0 hθ htq hunit hcast hx poly hp hz a ha r hr coeff read (ready _ ind rat nx ny r hr)

end Q484.HeightFull


