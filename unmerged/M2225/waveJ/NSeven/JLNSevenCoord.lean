import JKCoord

open Filter Topology
namespace Q484.AddGauss

theorem n7_exp_derivative_of_log_remainder
    {L : Type} [NontriviallyNormedField L] {n : ℕ}
    {P : Type*} (coord : P → (Fin n → L)) (e : (Fin n → L) → P)
    (logCoord : (Fin n → L) → (Fin n → L))
    (han : AnalyticAt L (coord ∘ e) 0)
    (hz : coord (e 0) = 0)
    (hrem : HasFDerivAt (fun x => logCoord x - x)
      (0 : (Fin n → L) →L[L] (Fin n → L)) 0)
    (hinv : ∀ᶠ z in 𝓝 (0 : Fin n → L), logCoord (coord (e z)) = z) :
    HasFDerivAt (coord ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0 := by
  refine n7_exp_derivative_of_local_log coord e logCoord han ?_ hinv
  rw [Function.comp_apply, hz]
  have h := hrem.add (hasFDerivAt_id (𝕜 := L) (0 : Fin n → L))
  change HasFDerivAt (fun x => logCoord x - x + x)
    (0 + ContinuousLinearMap.id L (Fin n → L)) 0 at h
  simpa only [sub_add_cancel, zero_add] using h

end Q484.AddGauss
