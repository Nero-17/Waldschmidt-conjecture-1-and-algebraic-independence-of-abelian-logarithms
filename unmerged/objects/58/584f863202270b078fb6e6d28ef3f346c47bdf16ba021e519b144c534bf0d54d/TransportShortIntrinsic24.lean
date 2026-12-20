import Q484.CrystalFull.TransportLineCrystal
import Q484.CrystalFull.TransportShortPairGrowN6
open Filter IsLocalRing
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal
variable {σ ι F R : Type*} [CommRing R] [Field F] [CharZero F]
    {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option quotPrecheck false
local notation "Ball" => traceTransportBall K
local notation "emb" => (traceTransportBall K).subtype


theorem transportShortIntrinsic24
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic] [H'.IsElliptic]
    (hs : H.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf)))
    (ht : H'.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf))) :
    let W := (jetModelUniversal L).map (traceIntegralConstant f hf)
    ∃ T : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic H H' T ∧ (T⁻¹).det = 1 ∧
    ShortGrowEventN6 hball emb H H' W (transportShortEntry H) (transportShortEntry H') T r ∧
    ∀ S : Matrix (Fin 2) (Fin 2) K, IsUnit S →
      ShortGrowEventN6 hball emb H H' W (transportShortEntry H) (transportShortEntry H') S r →
      TransportLineIntrinsic H H' S := by
  intro W
  obtain ⟨T,line,det,stable⟩ := transportLineCrystal hq hpow hx hu hball f hf inj hℓ hπ L H H' hs ht
  refine ⟨T,line,det,stable,?_⟩
  intro S unit grow
  unfold ShortGrowEventN6 at grow
  obtain ⟨n,⟨a,b,ha,eq⟩,c,d,_,e⟩ := (stable.and grow).exists
  have gauge : IsUnit (traceGauge (-transportShortEntry H)) := by
    rw [Matrix.isUnit_iff_isUnit_det,trace_gauge_det]
    exact isUnit_one
  have same : T⁻¹ = S⁻¹ := (ha.mul gauge).mul_left_cancel (eq.trans e.symm)
  have ut : IsUnit T⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det]; exact isUnit_one)
  have ts : T = S := by
    apply ut.mul_left_cancel
    rw [Matrix.nonsing_inv_mul _ (by
      rw [Matrix.det_nonsing_inv] at det
      exact isUnit_iff_ne_zero.mpr (by intro h; simp [h] at det)),same,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)]
  exact ts ▸ line
#print axioms transportShortIntrinsic24
end Q484.CrystalFull
