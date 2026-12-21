import Q484.CrystalFull.JetMovingEndpoint
import Q484.CrystalFull.JetEndpointInvariant

namespace Q484.CrystalFull
open Matrix MvPowerSeries
variable {K σ : Type*} [NormedField K] [IsUltrametricDist K]
    (u : K) (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (hL : ∀ i j, L i j ∈ jetConvergent u)
    (B : Matrix (Fin 2) (Fin 2) K)
    (hB : jetEndpointMatrix u L hL * B = 1) (ξ : σ → Fin 2 → K)

noncomputable def jetFrame (j : σ) (i : Fin 2) : jetConvergent u :=
  ⟨jetMovingColumn L (B *ᵥ ξ j) i, jetMovingColumn_mem u L hL _ i⟩

include hB in
theorem jetFrame_at (j : σ) (i : Fin 2) :
    jetAt u (jetFrame u L hL B ξ j i) = ξ j i := by
  rw [jetFrame,jetAt_movingColumn u L hL,Matrix.mulVec_mulVec,hB,Matrix.one_mulVec]

theorem jetFrame_center (init : L.map PowerSeries.constantCoeff = 1) (j : σ) (i : Fin 2) :
    PowerSeries.constantCoeff (jetFrame u L hL B ξ j i).val = (B *ᵥ ξ j) i :=
  jetMovingColumn_center _ _ init i

variable [CompleteSpace K] [CharZero K]
include hB in
theorem jetFrame_endpoint {ρ δ M : ℝ} (hr : 0 < ρ) (hd : 0 < δ)
    (hu : ‖u‖ < ρ) (X Y b : MvPowerSeries (Option σ) K)
    (hx : (mixedJetRadius ρ δ hr hd).Bound X M)
    (hy : (mixedJetRadius ρ δ hr hd).Bound Y M)
    (hb : (mixedJetRadius ρ δ hr hd).Bound b M)
    (c : jetConvergent u)
    (dx : ∀ j, pderiv (some j) X = Y*jetULift (jetMovingColumn L (B *ᵥ ξ j) 0))
    (dy : ∀ j, pderiv (some j) Y =
      (6*X^2-jetULift c.val)*jetULift (jetMovingColumn L (B *ᵥ ξ j) 0))
    (db : ∀ j, pderiv (some j) b = X*jetULift (jetMovingColumn L (B *ᵥ ξ j) 0) +
      jetULift (jetMovingColumn L (B *ᵥ ξ j) 1))
    (U V W : MvPowerSeries σ K)
    (hU : (∑' n, PowerSeries.coeff n (jetZeroRestriction X) * u^n) = constantCoeff U)
    (hV : (∑' n, PowerSeries.coeff n (jetZeroRestriction Y) * u^n) = constantCoeff V)
    (hW : (∑' n, PowerSeries.coeff n (jetZeroRestriction b) * u^n) = constantCoeff W)
    (dU : ∀ j, pderiv j U = V*C (ξ j 0))
    (dV : ∀ j, pderiv j V = (6*U^2-C (jetAt u c))*C (ξ j 0))
    (dW : ∀ j, pderiv j W = U*C (ξ j 0)+C (ξ j 1)) :
    jetEndpoint u X = U ∧ jetEndpoint u Y = V ∧ jetEndpoint u b = W := by
  refine jetEndpoint_invariant hr hd u hu X Y b hx hy hb
    (fun j => jetFrame u L hL B ξ j 0) (fun j => jetFrame u L hL B ξ j 1)
    c dx dy db U V W hU hV hW ?_ ?_ ?_
  · simpa only [jetFrame_at u L hL B hB ξ] using dU
  · simpa only [jetFrame_at u L hL B hB ξ] using dV
  · simpa only [jetFrame_at u L hL B hB ξ] using dW

end Q484.CrystalFull
