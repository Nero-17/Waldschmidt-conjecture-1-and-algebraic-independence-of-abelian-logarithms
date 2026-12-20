import Q484.HeightFull.RankStopActualWaveRead
import Q484.HeightFull.RankStopWaveFinishSmall
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial Q484.HeightFull Topology Q484.HeightGrid.Direct
open scoped Classical
local instance rankWaveFinishGeometryPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))]
open Q484.Local Q484.AddSection Q484.AddGraph Q484.AddChange Q484.Projection.ProjectiveChart
open Q484.Height.MarkedProjection Q484.HeightFull.MarkedArchClassical Q484.Mixed
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5200000
set_option maxRecDepth 5000

open Q484.HeightDisk
def RankStopWaveFinishGeometry
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (U : Set (bernardiFibre W p)) (V : Set ℚ_[p.val]) (R : PowerSeries ℚ)
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}
    {E : VectorExtension A} {plane : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion plane]
    {s : ∀ i, standardObject A plane i ⟶ E.total} {c : L}
    (data : MarkedArchClassical E plane s c (algebraMap ℚ L ((W.c₄ : ℚ)/12))) : Prop :=
    let f := rankFrameImage W hW L
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    let short := R₀ + PowerSeries.C ((W.b₂ : ℚ_[p.val])/12)
    ∃ threshold : ℕ, 0 < threshold ∧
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
      (∀ i, markedX (f (m • P i)) ≠ 0 ∧ markedY (f (m • P i)) ≠ 0) →
      let pts := fun i => m • P i
      let par := markedOrbitS (WeierstrassCurve.map W (Int.castRingHom ℚ))
      let den := fun x : (W.map (Int.castRingHom ℚ)).Point => (Nat.sqrt (bernardiX x).den : ℚ)
      let σ := bernardiSum short
      let t := fun x => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q x) -
        1 / (par x : ℚ_[p.val])
      ∀ S D : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS pts par j) →
      (∀ j, (D j : ℚ) = orbitDRatio pts den j) →
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) ≠ 0) →
      (∀ j, orbitΘ pts q σ j ≠ 0) →
      (∀ j, ‖orbitTq pts q t j‖ ≤ twistRadius p.val) →
      (∀ j, ‖((D j : ℚ) : ℚ_[p.val]) / orbitΘ pts q σ j‖ = 1) →
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) * ((D j : ℚ) : ℚ_[p.val]) =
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
      RankStopWaveResult Ω p.val r f a x)

end Q484.Height
