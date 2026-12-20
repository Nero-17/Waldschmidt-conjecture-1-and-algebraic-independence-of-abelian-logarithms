import Q484.HeightFull.RankStopActualPeriod
import Q484.HeightFull.RankStopActualChart
import Q484.HeightFull.RankStopActualFlow
import Q484.HeightComplex.MarkedArchLegendre
import Q484.HeightFull.RankStopStagePeriod

namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightGrid Q484.HeightFull Matrix
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c : L}

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true
open Q484.HeightDisk
theorem rankStopActualFrame (D : WeierstrassCurve.Affine ℤ)
    {I : Type} {J : I → Type} [∀ i, IsEmpty (J i)]
    (data : MarkedArchClassical E e s c (algebraMap ℚ L ((D.c₄ : ℚ)/12)))
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (hd : (twistPeriods data.Λ data.quasi).det = twistTau) :
    let Wbase : WeierstrassCurve ℚ := D.map (Int.castRingHom ℚ)
    let U := (twistPeriods data.Λ data.quasi).adjugate
    let hΩ : U.det ≠ 0 := (twist_det _ hd).trans_ne Q484.Mixed.complexTorusPeriod_ne
    let Ω := canonicalFrame U hΩ
    let curve := chosenTowerChart (J:=J) E e s c (algebraMap ℚ L ((D.c₄ : ℚ)/12)) data hζ
    ∃ W T₁ : PowerSeries ℚ,
    (∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v)) ∧
    LongWEquation Wbase W ∧
    PowerSeries.derivative (PowerSeries.X*T₁) =
      PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W) ∧
    U.det = 2 * Real.pi * Complex.I ∧
    (Ω (1,0)).1 = data.periods.a ∧ (Ω (0,1)).1 = data.periods.b ∧
    (∀ z, curve.S z = 0 → deriv curve.S z ≠ 0) ∧
    (∀ z, curve.S z = 0 → ∃ k, z = FW.period data.periods k) ∧
    Wbase.b₂ = (D.b₂ : ℚ) ∧ Wbase.c₄ / 12 = (D.c₄ : ℚ) / 12 ∧
    Wbase.c₆ / 216 = (D.c₆ : ℚ) / 216 := by
  intro Wbase U hΩ Ω curve
  obtain ⟨W,T₁,hw₀,hflow,coeffs⟩ := rankStopActualFlow D
  obtain ⟨hU,hdet,ha₀,hb₀⟩ := rankStopActualPeriod data hd
  obtain ⟨simple,zeros⟩ := rankStopActualChart (J:=J) data hζ
  exact ⟨W,T₁,hU,hw₀,hflow,hdet,ha₀,hb₀,simple,zeros,coeffs⟩

#print axioms rankStopActualFrame
end Q484.Height
