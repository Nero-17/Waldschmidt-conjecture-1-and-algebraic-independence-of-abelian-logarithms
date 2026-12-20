import Q484.CrystalFull.JetULift
import Q484.CrystalFull.JetSubstituteChain
namespace Q484.CrystalFull
open MvPowerSeries
variable {σ F : Type*} [CommRing F] [Fintype σ]

noncomputable def jetLinear (v : σ → PowerSeries F) : MvPowerSeries (Option σ) F :=
  ∑ i, X (some i) * jetULift (v i)

@[simp] theorem jetLinear_restrict (v : σ → PowerSeries F) :
    jetZeroRestriction (jetLinear v) = 0 := by
  classical
  have hx (i : σ) : jetZeroRestriction (X (some i) : MvPowerSeries (Option σ) F) = 0 := by
    apply PowerSeries.ext
    intro n
    rw [jetZeroRestriction_coeff,coeff_X,if_neg,map_zero]
    intro h
    have := congrArg (fun d : Option σ →₀ ℕ => d (some i)) h
    simp at this
  simp [jetLinear,hx]

@[simp] theorem jetLinear_constant (v : σ → PowerSeries F) :
    constantCoeff (jetLinear v) = 0 := by
  simp [jetLinear]

theorem jetLinear_partial (v : σ → PowerSeries F) (j : σ) :
    pderiv (some j) (jetLinear v) = jetULift (v j) := by
  classical
  unfold jetLinear
  rw [map_sum,Finset.sum_eq_single j]
  · simp [Derivation.leibniz,jetULift_pderiv_some]
  · intro i _ hi
    simp [Derivation.leibniz,jetULift_pderiv_some,pderiv_X_of_ne (mt Option.some.inj hi)]
  · simp

theorem jetLinear_eval (v : σ → PowerSeries F)
    (h : PowerSeries (PowerSeries F) →+* MvPowerSeries (Option σ) F)
    (hz : h PowerSeries.X = jetLinear v)
    (hc : ∀ a, h (PowerSeries.C a) = jetULift a)
    (f : PowerSeries (PowerSeries F)) :
    jetZeroRestriction (h f) = PowerSeries.constantCoeff f ∧
    ∀ j, pderiv (some j) (h f) = h (PowerSeries.derivative f) * jetULift (v j) := by
  constructor
  · conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const f]
    rw [map_add,map_mul,hz,hc,map_add,map_mul,jetLinear_restrict,zero_mul,zero_add,
      jetZeroRestriction_jetULift]
  · intro j
    rw [jetSubstitute_chain h (by rw [hz,jetLinear_constant]) (some j)
      (fun a => by rw [hc,jetULift_pderiv_some]) f,hz,jetLinear_partial,mul_comm]

end Q484.CrystalFull
