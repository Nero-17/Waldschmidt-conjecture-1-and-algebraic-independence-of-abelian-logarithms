import Q484.CrystalFull.JetEndpointInvariant
import Q484.CrystalFull.JetMovingColumn

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ I K : Type*} [Field K] [CharZero K]

noncomputable def jetCenter : MvPowerSeries (Option σ) K →+* MvPowerSeries σ K :=
  (MvPowerSeries.map PowerSeries.constantCoeff).comp jetSlice

theorem jetCenter_coeff (f : MvPowerSeries (Option σ) K) (d : σ →₀ ℕ) :
    coeff d (jetCenter f) = coeff (d.mapDomain some) f := by
  rw [jetCenter,RingHom.comp_apply,coeff_map,← PowerSeries.coeff_zero_eq_constantCoeff,
    jetSlice_coeff]
  simp

theorem jetCenter_eval (g : I → MvPowerSeries (Option σ) K) (P : MvPolynomial I K) :
    jetCenter (MvPolynomial.aeval g P) = MvPolynomial.aeval (jetCenter ∘ g) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C]
    change jetCenter (C a) = C a
    simp [jetCenter,← jetULift_C,jetSlice_jetULift]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,MvPolynomial.aeval_X,Function.comp_apply]

theorem jetCenter_partial (f : MvPowerSeries (Option σ) K) (j : σ) :
    pderiv j (jetCenter f) = jetCenter (pderiv (some j) f) := by
  simp only [jetCenter,RingHom.comp_apply,jetSlice_pderiv_some,jetMap_partial]

theorem jetCenter_lift (f : PowerSeries K) :
    jetCenter (σ := σ) (jetULift f) = C (PowerSeries.constantCoeff f) := by
  simp [jetCenter,jetSlice_jetULift]

theorem jetCenter_constant (f : MvPowerSeries (Option σ) K) :
    constantCoeff (jetCenter f) = PowerSeries.constantCoeff (jetZeroRestriction f) := by
  simp [jetCenter]

theorem jetCenter_frame (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (init : L.map PowerSeries.constantCoeff = 1)
    (B : Matrix (Fin 2) (Fin 2) K) (ξ : σ → Fin 2 → K)
    (X Y b : MvPowerSeries (Option σ) K) (c : PowerSeries K)
    (dx : ∀ j, pderiv (some j) X = Y*jetULift (jetMovingColumn L (B *ᵥ ξ j) 0))
    (dy : ∀ j, pderiv (some j) Y =
      (6*X^2-jetULift c)*jetULift (jetMovingColumn L (B *ᵥ ξ j) 0))
    (db : ∀ j, pderiv (some j) b = X*jetULift (jetMovingColumn L (B *ᵥ ξ j) 0) +
      jetULift (jetMovingColumn L (B *ᵥ ξ j) 1))
    (U V W : MvPowerSeries σ K)
    (hU : PowerSeries.constantCoeff (jetZeroRestriction X) = constantCoeff U)
    (hV : PowerSeries.constantCoeff (jetZeroRestriction Y) = constantCoeff V)
    (hW : PowerSeries.constantCoeff (jetZeroRestriction b) = constantCoeff W)
    (dU : ∀ j, pderiv j U = V*C ((B *ᵥ ξ j) 0))
    (dV : ∀ j, pderiv j V = (6*U^2-C (PowerSeries.constantCoeff c))*C ((B *ᵥ ξ j) 0))
    (dW : ∀ j, pderiv j W = U*C ((B *ᵥ ξ j) 0)+C ((B *ᵥ ξ j) 1)) :
    jetCenter X = U ∧ jetCenter Y = V ∧ jetCenter b = W := by
  refine jetEndpointUnique (fun j => (B *ᵥ ξ j) 0) (fun j => (B *ᵥ ξ j) 1)
    (PowerSeries.constantCoeff c) _ _ _ _ _ _ ((jetCenter_constant X).trans hU)
    ((jetCenter_constant Y).trans hV) ((jetCenter_constant b).trans hW) ?_ ?_ ?_ dU dV dW
  all_goals
    intro j
    simp only [jetCenter_partial,dx,dy,db,map_mul,map_pow,map_ofNat,map_add,map_sub,
      jetCenter_lift,jetMovingColumn_center L _ init]

end Q484.CrystalFull
