import Q484.Height.BernardiRegular
import Q484.Height.BernardiCorrection
import Q484.Height.BernardiUnique
import Q484.Height.BernardiValue

namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology

theorem n20_sigma_identify {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (B S E U V D H : PowerSeries K) (b₂ : K)
    (hd : D ≠ 0) (hB : B = X * U) (hV : S * E = X * V)
    (hu : constantCoeff U = 1) (hv : constantCoeff V = 1)
    (du : constantCoeff (derivative U) = 0) (dv : constantCoeff (derivative V) = 0)
    (ode : derivative E = C (2 * (b₂ / 24)) * X * E)
    (hs : D * sigmaCurv S = H * S^2)
    (hb : D * sigmaCurv B = (H + D * C (b₂ / 12)) * B^2)
    (bern sigma exp : K → K)
    (hbern : ∀ᶠ z in 𝓝 (0 : K), SeriesValue z B (bern z))
    (hsigma : ∀ᶠ z in 𝓝 (0 : K), SeriesValue z S (sigma z))
    (hexp : ∀ᶠ z in 𝓝 (0 : K), SeriesValue z E (exp (b₂ * z^2 / 24))) :
    B = S * E ∧ ∀ᶠ z in 𝓝 (0 : K), bern z = sigma z * exp (b₂ * z^2 / 24) := by
  have hn : constantCoeff V ≠ 0 := by rw [hv]; exact one_ne_zero
  have hne : V ≠ 0 := by intro h; apply hn; rw [h,map_zero]
  let w := U * V⁻¹
  have hw : w * V = U := by
    rw [show w = U * V⁻¹ from rfl,mul_assoc,PowerSeries.inv_mul_cancel V hn,mul_one]
  have hc : constantCoeff w = 1 := by
    unfold w
    rw [map_mul,hu,PowerSeries.constantCoeff_inv,hv,inv_one,one_mul]
  have hw' := congrArg (fun F : PowerSeries K => constantCoeff (derivative F)) hw
  change constantCoeff (derivative (w * V)) = constantCoeff (derivative U) at hw'
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,hv,dv,du,
    mul_zero,zero_add,one_mul] at hw'
  have he : D * sigmaCurv E = D * C (b₂ / 12) * E^2 := by
    rw [bernardi_correction_curv E (b₂ / 24) ode,
      show 2 * (b₂ / 24) = b₂ / 12 by ring,mul_assoc]
  have heq : B = S * E := by
    apply bernardi_ratio_unique hd (show S * E ≠ 0 by rw [hV]; exact mul_ne_zero X_ne_zero hne)
      _ hc hw' hb (sigmaCurv_cleared_mul hs he)
    rw [hB,hV,← hw]
    ring
  refine ⟨heq,?_⟩
  filter_upwards [hbern,hsigma,hexp] with z hz hs' he'
  exact hz.unique_of_eq (hs'.mul he') heq

theorem n20_eta {K G : Type*} [Field K] [CharZero K] [AddCommGroup G]
    (logp : K → K) (x : G → ℚ) (z : G → K) (bern sigma exp : K → K)
    (b₂ : K) (P : G) (hz : P ≠ 0 → bern (z P) = sigma (z P) * exp (b₂ * z P^2 / 24)) :
    bernardiHeight logp x (bern ∘ z) 0 = 0 ∧
    (P ≠ 0 → bernardiHeight logp x (bern ∘ z) P =
      2 * logp (((Nat.sqrt (x P).den : ℚ) : K) / (sigma (z P) * exp (b₂ * z P^2 / 24)))) := by
  classical
  refine ⟨by simp [bernardiHeight],fun h => ?_⟩
  simp only [bernardiHeight,if_neg h,Function.comp_apply,hz h]
end Q484.Height
