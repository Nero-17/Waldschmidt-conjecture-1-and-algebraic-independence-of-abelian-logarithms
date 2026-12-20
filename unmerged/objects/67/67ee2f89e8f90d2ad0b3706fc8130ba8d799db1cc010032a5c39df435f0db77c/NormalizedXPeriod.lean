import Q484.HeightFull.NormalizedXBoth
import Q484.HeightFull.ShortSigma
import Q484.HeightDisk.LongEquation

namespace Q484.Height
open PowerSeries Filter Topology Q484.HeightDisk Q484.HeightGrid
set_option maxHeartbeats 1200000

theorem normalizedX_period {K L : Type} [Field K] [CharZero K] [NormedField L] [CharZero L]
    (f : K →+* ℂ) (g : K →+* L) (g₂ g₃ : K) (Λ : PeriodPair)
    {S A ζ : ℂ → ℂ} (d : SlopeDisc S A Λ.weierstrassP Λ.derivWeierstrassP ζ ⊤)
    (zero : ∀ w ∈ Λ.lattice, S w = 0)
    (dz : ∀ w, S w ≠ 0 → HasDerivAt ζ (-Λ.weierstrassP w) w)
    (hf₂ : f g₂ = Λ.g₂) (hf₃ : f g₃ = Λ.g₃)
    (E : WeierstrassCurve L) (W T : PowerSeries L)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (hg₂ : g g₂ = E.c₄/12) (hg₃ : g g₃ = E.c₆/216) :
    ∃ F : PowerSeries K, PowerSeries.map f F = shortLaurent S ∧
      PowerSeries.map g F = longX W⁻¹ T E.b₂ := by
  obtain ⟨ha,hA⟩ := longX_equation E W T hw hflow
  have ne := short_sigma_near d
  refine normalizedX_both f g g₂ g₃ (y := Λ.derivWeierstrassP) _
    (by rw [← coeff_zero_eq_constantCoeff,shortLaurent_zero]) ha
    (shortLaurent_series d (ne.mono dz)) (ne.mono fun q hq => d.dx q trivial hq) ?_ ?_
  · rw [hf₂,hf₃]
    exact ne.mono fun q hq => Λ.derivWeierstrassP_sq q (fun h => hq (zero q h))
  · rw [hg₂,hg₃]
    exact hA
#print axioms normalizedX_period
end Q484.Height
