import Q484.HeightComplex.TaylorJet

open Filter Topology
namespace Q484.Height
set_option maxHeartbeats 1000000

/-- It suffices to check the finitely many individual invariant vector fields
on a neighbourhood of the row, before forming arbitrary complex combinations. -/
theorem taylorAlongDirections {n : ℕ} (p : Fin n → ℂ)
    (v : Fin n → Fin n → ℂ) (f : (Fin n → ℂ) → ℂ)
    (w : Fin n → (Fin n → ℂ) → ℂ)
    (ha : AnalyticAt ℂ f p)
    (hd : ∀ i, ∀ᶠ y in 𝓝 p, fderiv ℂ f y (v i) = w i y)
    (z : Fin n → ℂ) :
    ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => f (p + ∑ i, (a • z) i • v i))
        (∑ i, z i * w i (p + ∑ l, (t • z) l • v l)) t := by
  let u := ∑ i, z i • v i
  let γ := fun t : ℂ => p + t • u
  have hγ (t : ℂ) : HasDerivAt γ u t := by
    simpa [γ] using (((hasDerivAt_id' t).smul_const u).const_add p)
  have hlim : Tendsto γ (𝓝 0) (𝓝 p) := by
    simpa [γ] using (hγ 0).continuousAt.tendsto
  have he (t : ℂ) : p + ∑ i, (t • z) i • v i = γ t := by
    simp only [γ, u, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [he]
  filter_upwards [hlim.eventually ha.eventually_analyticAt,
    hlim.eventually (eventually_all.mpr hd)] with t ht hw
  have hh := ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t (hγ t)
  simpa only [u, map_sum, map_smul, smul_eq_mul, hw, Function.comp_def] using hh

#print axioms taylorAlongDirections
end Q484.Height
