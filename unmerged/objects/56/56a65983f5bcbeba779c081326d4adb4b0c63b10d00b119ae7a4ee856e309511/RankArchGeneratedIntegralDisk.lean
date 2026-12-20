import Q484.HeightComplex.RankArchPlaneFlow
import Q484.HeightDisk.ModelUnique
import Q484.HeightDisk.LongGroupEquiv

namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk PowerSeries
set_option maxHeartbeats 1200000

theorem rankArchGeneratedIntegralDisk {F L : Type} [Field F]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (B : WeierstrassCurve.Affine ℤ) (σ : F →+* L)
    [inst : ((WeierstrassCurve.map B (Int.castRingHom F)).map σ).IsElliptic]
    (W₁ T₁ : PowerSeries ℚ)
    (hw₁ : LongWEquation (WeierstrassCurve.map B (Int.castRingHom ℚ)) W₁)
    (flow₁ : derivative (X*T₁) = PowerSeries.subst (X*T₁)
      (longField (WeierstrassCurve.map B (Int.castRingHom ℚ)) W₁)) :
    let E := (WeierstrassCurve.map B (Int.castRingHom F)).map σ
    letI : E.IsElliptic := inst
    ∃ H : AddSubgroup E.toAffine.Point, ∃ e : parameterDisk prime L ≃+ H,
      (∀ q : parameterDisk prime L, (e q).val = longGroupPoint E
        (PowerSeries.map (algebraMap ℚ L) W₁) (PowerSeries.map (algebraMap ℚ L) T₁) q.val) ∧
      ∀ P : E.toAffine.Point, P ∈ H ↔
        P = 0 ∨ ∃ (x y : L) (h : E.toAffine.Nonsingular x y),
          P = .some x y h ∧ (prime:ℝ)^12 ≤ ‖x‖ := by
  intro E instE
  obtain ⟨h1,h2,h3,h4,h6,hw,hflow⟩ := rankArchPlaneFlow B σ (algebraMap ℚ L) W₁ T₁ hw₁ flow₁
  obtain ⟨W,T,hW,hT,H,e,he,mem⟩ := longGroupEquiv prime E h1 h2 h3 h4 h6
  obtain ⟨eqW,eqT⟩ := modelSeries_unique E W T _ _ hW hT hw hflow
  subst W T
  exact ⟨H,e,he,mem⟩

#print axioms rankArchGeneratedIntegralDisk
end Q484.HeightFull

