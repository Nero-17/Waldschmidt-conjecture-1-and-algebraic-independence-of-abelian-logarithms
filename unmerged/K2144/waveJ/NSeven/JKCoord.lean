import Q484.AddGauss.LocalField

open Filter Topology
namespace Q484.AddGauss

theorem n7_exp_derivative_of_local_log
    {L : Type} [NontriviallyNormedField L] {n : ℕ}
    {P : Type*} (coord : P → (Fin n → L)) (e : (Fin n → L) → P)
    (logCoord : (Fin n → L) → (Fin n → L))
    (han : AnalyticAt L (coord ∘ e) 0)
    (hlog : HasFDerivAt logCoord (ContinuousLinearMap.id L (Fin n → L))
      ((coord ∘ e) 0))
    (hinv : ∀ᶠ z in 𝓝 (0 : Fin n → L), logCoord (coord (e z)) = z) :
    HasFDerivAt (coord ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0 := by
  have hd := han.differentiableAt.hasFDerivAt
  have hc := hlog.comp (0 : Fin n → L) hd
  have heq : (id : (Fin n → L) → (Fin n → L)) =ᶠ[𝓝 0]
      logCoord ∘ (coord ∘ e) := hinv.mono fun _ h => h.symm
  have hu := (hc.congr_of_eventuallyEq heq).unique
    (hasFDerivAt_id (𝕜 := L) (0 : Fin n → L))
  have hf : fderiv L (coord ∘ e) 0 = ContinuousLinearMap.id L (Fin n → L) := by
    ext z i
    exact congrArg (fun f : (Fin n → L) →L[L] (Fin n → L) => f z i) hu
  rw [hf] at hd
  exact hd

end Q484.AddGauss
