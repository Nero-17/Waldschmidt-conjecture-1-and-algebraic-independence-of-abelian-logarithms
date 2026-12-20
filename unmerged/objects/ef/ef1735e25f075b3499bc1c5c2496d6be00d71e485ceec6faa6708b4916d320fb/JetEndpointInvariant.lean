import Q484.CrystalFull.JetEndpoint
import Q484.CrystalFull.JetChangeEndpoint
import Q484.CrystalFull.JetSlicePartial

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ K : Type*} [NormedField K] [IsUltrametricDist K]

theorem jetEndpoint_constant (u : K) (f : MvPowerSeries (Option σ) K) :
    constantCoeff (jetEndpoint u f) =
      ∑' n, PowerSeries.coeff n (jetZeroRestriction f) * u^n := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change (∑' n, coeff ((0 : σ →₀ ℕ).mapDomain some + Finsupp.single none n) f * u^n) = _
  simp only [jetZeroRestriction_coeff,Finsupp.mapDomain_zero,zero_add]

variable [CompleteSpace K] [CharZero K]

theorem jetEndpoint_invariant {ρ δ M : ℝ} (hr : 0 < ρ) (hd : 0 < δ)
    (u : K) (hu : ‖u‖ < ρ) (X Y b : MvPowerSeries (Option σ) K)
    (hx : (mixedJetRadius ρ δ hr hd).Bound X M)
    (hy : (mixedJetRadius ρ δ hr hd).Bound Y M)
    (hb : (mixedJetRadius ρ δ hr hd).Bound b M)
    (v w : σ → jetConvergent u) (c : jetConvergent u)
    (dx : ∀ j, pderiv (some j) X = Y*jetULift (v j).val)
    (dy : ∀ j, pderiv (some j) Y = (6*X^2-jetULift c.val)*jetULift (v j).val)
    (db : ∀ j, pderiv (some j) b = X*jetULift (v j).val+jetULift (w j).val)
    (U V B : MvPowerSeries σ K)
    (hU : (∑' n, PowerSeries.coeff n (jetZeroRestriction X) * u^n) = constantCoeff U)
    (hV : (∑' n, PowerSeries.coeff n (jetZeroRestriction Y) * u^n) = constantCoeff V)
    (hB : (∑' n, PowerSeries.coeff n (jetZeroRestriction b) * u^n) = constantCoeff B)
    (dU : ∀ j, pderiv j U = V*C (jetAt u (v j)))
    (dV : ∀ j, pderiv j V = (6*U^2-C (jetAt u c))*C (jetAt u (v j)))
    (dB : ∀ j, pderiv j B = U*C (jetAt u (v j))+C (jetAt u (w j))) :
    jetEndpoint u X = U ∧ jetEndpoint u Y = V ∧ jetEndpoint u b = B := by
  refine JetChange.endpoint_unique (jetEndpoint_change hr hd u hu X hx)
    (jetEndpoint_change hr hd u hu Y hy) (jetEndpoint_change hr hd u hu b hb)
    v w c ?_ ?_ ?_ U V B ((jetEndpoint_constant u X).trans hU)
    ((jetEndpoint_constant u Y).trans hV) ((jetEndpoint_constant u b).trans hB)
    dU dV dB
  · intro j
    rw [← jetSlice_pderiv_some,dx,map_mul,jetSlice_jetULift]
  · intro j
    simp only [← jetSlice_pderiv_some,dy,map_mul,map_pow,map_ofNat,map_sub,jetSlice_jetULift]
  · intro j
    rw [← jetSlice_pderiv_some,db,map_add,map_mul,jetSlice_jetULift,jetSlice_jetULift]

end Q484.CrystalFull
