import Q484.HeightComplex.RankArchPlaneFlow
import Q484.HeightDisk.ModelUnique
import Q484.HeightDisk.LongGroupEquiv

namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk PowerSeries
open scoped Classical
set_option maxHeartbeats 1200000

theorem rankArchGeneratedIntegralDisk {F L : Type} [Field F]
    [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (prime : ℕ) [hp : Fact prime.Prime] [NormedAlgebra ℚ_[prime] L]
    (B : WeierstrassCurve.Affine ℤ) (σ : F →+* L)
    (W₁ T₁ : PowerSeries ℚ)
    (hw₁ : LongWEquation (WeierstrassCurve.map B (Int.castRingHom ℚ)) W₁)
    (flow₁ : derivative (X*T₁) = PowerSeries.subst (X*T₁)
      (longField (WeierstrassCurve.map B (Int.castRingHom ℚ)) W₁)) :
    let M₀ := WeierstrassCurve.map B (Int.castRingHom F)
    ∀ [ell : (M₀.map σ).IsElliptic],
    ∃ H : AddSubgroup (M₀.map σ).toAffine.Point, ∃ e : parameterDisk prime L ≃+ H,
      (∀ q : parameterDisk prime L, (e q).val = longGroupPoint (M₀.map σ)
        (PowerSeries.map (algebraMap ℚ L) W₁) (PowerSeries.map (algebraMap ℚ L) T₁) q.val) ∧
      ∀ P : (M₀.map σ).toAffine.Point, P ∈ H ↔
        P = 0 ∨ ∃ (x y : L) (h : (M₀.map σ).toAffine.Nonsingular x y),
          P = .some x y h ∧ (prime:ℝ)^12 ≤ ‖x‖ := by
  intro M₀ instE
  obtain ⟨h1,h2,h3,h4,h6,hw,hflow⟩ := rankArchPlaneFlow B σ (algebraMap ℚ L) W₁ T₁ hw₁ flow₁
  obtain ⟨W,T,hW,hT,H,e,he,mem⟩ := longGroupEquiv prime (M₀.map σ) h1 h2 h3 h4 h6
  obtain ⟨eqW,eqT⟩ := modelSeries_unique (M₀.map σ) W T _ _ hW hT hw hflow
  subst W T
  exact ⟨H,e,he,mem⟩

#print axioms rankArchGeneratedIntegralDisk
end Q484.HeightFull



