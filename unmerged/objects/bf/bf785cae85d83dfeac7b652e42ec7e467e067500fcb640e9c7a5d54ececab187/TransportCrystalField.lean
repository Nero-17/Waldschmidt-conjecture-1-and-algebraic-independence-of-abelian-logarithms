import Q484.CrystalFull.TransportShortDescend
import Q484.CrystalFull.TransportLineCrystal
import Q484.CrystalFull.JetManyFramesIntrinsic
import Q484.CrystalFull.TransportShortNormalized
import Q484.CrystalFull.TransportActualFiber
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

theorem transportCrystalField
    {D : Type} [NormedField D] [CharZero D] [IsUltrametricDist D] [CompleteSpace D]
    (i : D →+* K) (hi : Isometry i)
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H H' : WeierstrassCurve (traceTransportBall D)) [H.IsElliptic] [H'.IsElliptic]
    (same : H.map (residue _) = H'.map (residue _))
    (hs : (H.map (transportBallEmbedding i hi)).map (residue _) =
      L.map ((residue Ball).comp (f.codRestrict Ball hf))) :
    let W := (jetModelUniversal L).map (traceIntegralConstant f hf)
    let j := transportBallEmbedding i hi
    ∃ U, TransportLineIntrinsic H H' U ∧ (U⁻¹).det = 1 ∧
      (∀ V, TransportLineIntrinsic H H' V → V = U) ∧
      ∀ C, CrystalShortCompare ℓ r (H.map j) (H'.map j) W C ↔ C = (U⁻¹).map i := by
  intro W j
  have he (x y : traceTransportBall D) (h : residue _ x = residue _ y) :
      residue Ball (j x) = residue Ball (j y) := by
    apply (jetModelBall_residue_eq_iff _ _).mpr
    change ‖i x - i y‖ < 1
    rw [← dist_eq_norm,hi.dist_eq,dist_eq_norm]
    exact (jetModelBall_residue_eq_iff x y).mp h
  have ht : (H'.map j).map (residue _) = (H.map j).map (residue _) := by
    ext1
    · exact he _ _ (congrArg WeierstrassCurve.a₁ same.symm)
    · exact he _ _ (congrArg WeierstrassCurve.a₂ same.symm)
    · exact he _ _ (congrArg WeierstrassCurve.a₃ same.symm)
    · exact he _ _ (congrArg WeierstrassCurve.a₄ same.symm)
    · exact he _ _ (congrArg WeierstrassCurve.a₆ same.symm)
  have small : ‖(ℓ:D)‖ < 1 := by
    rw [← dist_zero_right,← hi.dist_eq,map_zero,map_natCast,dist_zero_right,hπ]
    exact (div_lt_iff₀ (show 0 < (ℓ : ℝ) by linarith)).mpr (by simpa using hℓ)
  exact transportShortDescend i hi same (ℓ:D)
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) small W
    (transportCrystalCompare hq hpow hx hu hball f hf inj hℓ hπ L _ _ hs (ht.trans hs))
#print axioms transportCrystalField
end Q484.CrystalFull
