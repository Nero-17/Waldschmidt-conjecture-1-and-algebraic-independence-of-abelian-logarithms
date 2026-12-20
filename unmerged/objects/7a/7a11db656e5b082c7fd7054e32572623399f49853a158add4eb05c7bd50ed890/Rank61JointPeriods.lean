import Q484.HeightFull.RankStopTowerPeriods
import Q484.HeightFull.RankStopStagePeriod
import Q484.HeightFull.ChosenTransportMatrix

namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Signed.Direct
open Matrix MvPolynomial
set_option maxHeartbeats 1600000
theorem rank61JointPeriods {I J F K : Type} [Field F] [Field K] [Algebra F K]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I)
    (P : (F →+* ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
    (det : ∀ σ, (P σ).det = twistTau)
    (Λ quasi : (F →+* ℂ) → ℤ × ℤ → ℂ)
    (periods : ∀ σ (v : ℤ × ℤ), P σ *ᵥ periodPair (v.1,v.2) =
      periodPair (Λ σ v, quasi σ v)) :
    ∀ σ : F →+* ℂ,
    let U := (P σ).adjugate
    let hτ : U.det ≠ 0 := (twist_det _ (det σ)).trans_ne Q484.Mixed.complexTorusPeriod_ne
    let Ω := canonicalFrame U hτ
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = (Λ σ v, quasi σ v)) ∧
    (∀ w : ℂ × ℂ, U *ᵥ periodPair w = periodPair (U.det • Ω.symm w)) ∧
    ∀ ρ : K →+* ℂ, ρ.comp (algebraMap F K) = σ →
    ∀ (x : MarkParam I J → ℂ) (n : ℂ) (hn : n ≠ 0),
    twistTau • markedIncrementMatrix row col x n hn Ω U hτ =
      samplePeriodMatrix I J ((P (ρ.comp (algebraMap F K))).adjugate) *
        (chosenTransportMatrix row col K).map (eval₂Hom ρ x) := by
  intro σ U hτ Ω
  obtain ⟨frame,act⟩ := rankStopStagePeriod (P σ) (det σ)
  refine ⟨fun v => pairEquiv.injective ((act (v.1,v.2)).symm.trans (periods σ v)),frame,?_⟩
  intro ρ hρ x n hn
  rw [hρ]
  have h := chosenTransportIncrement_map row col ρ x n hn Ω U hτ frame
  exact (congrArg (fun t : ℂ => t • markedIncrementMatrix row col x n hn Ω U hτ)
    (twist_det (P σ) (det σ)).symm).trans h
#print axioms rank61JointPeriods
end Q484.HeightFull

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Signed.Direct
open Matrix MvPolynomial MarkedArchClassical
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
theorem rank61ActualPeriods {I J : Type} [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (row col : J → I)
    (data : MarkedArchClassical E e s c g₂)
    (leg : classicalLegendreRelation) (der : classicalZetaDerivative)
    (hζ : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hx : ∀ z, data.S z ≠ 0 → data.X z = FW.wp data.periods z)
    (horient : 0 < (data.periods.a / data.periods.b).im) :
    let U := (twistPeriods data.Λ data.quasi).adjugate
    ∃ hτ : U.det ≠ 0,
    let Ω := canonicalFrame U hτ
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = (data.Λ v,data.quasi v)) ∧
    (∀ w : ℂ × ℂ, U *ᵥ periodPair w = periodPair (U.det • Ω.symm w)) ∧
    U.det = twistTau ∧ (Ω (1,0)).1 = data.periods.a ∧ (Ω (0,1)).1 = data.periods.b ∧
    ∀ {K : Type} [Field K] [Algebra L K] (ρ : K →ₐ[L] ℂ)
      (x : MarkParam I J → ℂ) (n : ℂ) (hn : n ≠ 0),
    twistTau • markedIncrementMatrix row col x n hn Ω U hτ =
      samplePeriodMatrix I J U * (chosenTransportMatrix row col K).map (eval₂Hom ρ.toRingHom x) := by
  intro U
  have hd := data.chartOmega leg der hζ hx horient
  have hτ : U.det ≠ 0 := (twist_det _ hd).trans_ne Q484.Mixed.complexTorusPeriod_ne
  obtain ⟨frame,dt,a,b⟩ := rankStopActualPeriod data hd
  refine ⟨hτ,rankStopTowerPeriods data hd,frame,dt,a,b,?_⟩
  intro K _ _ ρ x n hn
  have he : U.det = twistTau := dt
  rw [← he]
  exact chosenTransportIncrement_map row col ρ.toRingHom x n hn (canonicalFrame U hτ) U hτ frame
#print axioms rank61ActualPeriods
end Q484.HeightFull
