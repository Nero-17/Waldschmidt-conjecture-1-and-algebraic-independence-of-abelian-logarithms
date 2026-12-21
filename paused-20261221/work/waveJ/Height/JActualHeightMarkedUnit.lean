import Q484.Unnumbered20.ShortZero
namespace Q484.Height

theorem actualMarkedArgument {K : Type*} [NormedField K]
    (di dj dij σi σj σij : K)
    (hi : ‖di‖ = ‖σi‖) (hj : ‖dj‖ = ‖σj‖)
    (hij : ‖dij‖ = ‖σij‖)
    (hdi : di ≠ 0) (hdj : dj ≠ 0) (hsij : σij ≠ 0) :
    ‖dij * σi * σj / (di * dj * σij)‖ = 1 := by
  simp only [norm_div, norm_mul, ← hi, ← hj, hij]
  rw [show ‖σij‖ * ‖di‖ * ‖dj‖ = ‖di‖ * ‖dj‖ * ‖σij‖ by ring]
  exact div_self (mul_ne_zero
    (mul_ne_zero (norm_ne_zero_iff.mpr hdi) (norm_ne_zero_iff.mpr hdj))
    (norm_ne_zero_iff.mpr hsij))

theorem actualMarkedBranch {K : Type*} [NormedField K]
    {G : Type*} [AddCommGroup G] (d : G → K) (q : G → K) (σ : K → K) (logA logB : K → K)
    (agree : ∀ x, ‖x‖ = 1 → logA x = logB x)
    (x y : G) (t : K) (hq : q (x+y) = q x + q y)
    (hi : ‖d x‖ = ‖σ (q x)‖) (hj : ‖d y‖ = ‖σ (q y)‖)
    (hij : ‖d (x+y)‖ = ‖σ (q (x+y))‖)
    (hdi : d x ≠ 0) (hdj : d y ≠ 0) (hsij : σ (q x + q y) ≠ 0) :
    logA (d (x+y) * σ (q x) * σ (q y) / (d x * d y * σ (q x + q y))) + t * q y =
    logB (d (x+y) * σ (q x) * σ (q y) / (d x * d y * σ (q x + q y))) + t * q y := by
  rw [hq] at hij
  exact congrArg (fun z => z + t * q y)
    (agree _ (actualMarkedArgument _ _ _ _ _ _ hi hj hij hdi hdj hsij))

end Q484.Height

