import Q484.CrystalFull.TransportLineCrystal
import Q484.CrystalFull.TransportCrystalPullback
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


def CrystalShortCompare (p r : ℕ) [Fact p.Prime] [Algebra ℤ_[p] Ball]
    (H H' W : WeierstrassCurve Ball) [H.IsElliptic] [H'.IsElliptic] [W.IsElliptic]
    (C : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ A B : Matrix (Fin 2) (Fin 2) Ball,
    CrystalFrobPullback p (r*n) H W A ∧ CrystalFrobPullback p (r*n) H' W B ∧
    A.map emb * traceGauge (-transportShortEntry H) * C =
      B.map emb * traceGauge (-transportShortEntry H')

theorem transportCrystalCompare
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
    ∀ C, CrystalShortCompare ℓ r H H' W C ↔ C = T⁻¹ := by
  intro W
  obtain ⟨T,line,det,stable⟩ := transportLineCrystal hq hpow hx hu hball f hf inj hℓ hπ L H H' hs ht
  refine ⟨T,line,det,?_⟩
  intro C
  constructor
  · intro hC
    obtain ⟨n,⟨a,b,ha,eq⟩,A,B,hA,hB,hAB⟩ := (stable.and hC).exists
    rw [(crystalFrobPullback_iff a hball A).mp hA,(crystalFrobPullback_iff b hball B).mp hB] at hAB
    have unit : IsUnit (traceGauge (-transportShortEntry H)) := by
      rw [Matrix.isUnit_iff_isUnit_det,trace_gauge_det]
      exact isUnit_one
    exact (ha.mul unit).mul_left_cancel (hAB.trans eq.symm)
  · rintro rfl
    filter_upwards [stable] with n hn
    obtain ⟨a,b,_,eq⟩ := hn
    exact ⟨a.matrix hball,b.matrix hball,(crystalFrobPullback_iff a hball _).mpr rfl,
      (crystalFrobPullback_iff b hball _).mpr rfl,eq⟩
#print axioms transportCrystalCompare
end Q484.CrystalFull
