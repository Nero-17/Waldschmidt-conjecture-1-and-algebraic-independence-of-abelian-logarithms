import Q484.Crystal.ExceptionNeroFirstPeriodParameter
import Q484.MixedSlots.FirstPeriodVeluPer

namespace Q484.MixedSlots
open Filter Topology Q484.Crystal.NeroFirstCopy

theorem firstPeriodVeluChartDeriv
    (src dst g u : ℂ × ℂ → ℂ × ℂ)
    (df : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (hs : HasFDerivAt src (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0)
    (ht : HasFDerivAt dst (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0)
    (hg : HasFDerivAt g df.toContinuousLinearMap (src 0))
    (hu : u 0 = 0) (hdiff : DifferentiableAt ℂ u 0)
    (graph : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ), dst (u v) = g (src v)) :
    HasFDerivAt u df.toContinuousLinearMap 0 := by
  have ht' : HasFDerivAt dst (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (u 0) := by
    rw [hu]
    exact ht
  have eq := (ht'.comp 0 hdiff.hasFDerivAt).unique
    ((hg.comp 0 hs).congr_of_eventuallyEq graph)
  have he : fderiv ℂ u 0 = df.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun eq v
  rw [← he]
  exact hdiff.hasFDerivAt

theorem firstPeriodVeluChartPer {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (ex : ℂ × ℂ →+ G) (ey : ℂ × ℂ →+ H) (f : G →+ H)
    (src dst g u : ℂ × ℂ → ℂ × ℂ)
    (df : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (hs : HasFDerivAt src (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0)
    (ht : HasFDerivAt dst (ContinuousLinearMap.id ℂ (ℂ × ℂ)) 0)
    (hg : HasFDerivAt g df.toContinuousLinearMap (src 0))
    (hu : u 0 = 0) (hdiff : DifferentiableAt ℂ u 0)
    (graph : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ), dst (u v) = g (src v))
    (discrete : ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), ey y = 0 → y = 0)
    (lift : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ), ey (u v) = f (ex v)) :
    ∀ z, ex z = 0 → ey (df z) = 0 :=
  firstPeriodVeluPer ex ey f df u hu
    (firstPeriodVeluChartDeriv src dst g u df hs ht hg hu hdiff graph) discrete lift

#print axioms firstPeriodVeluChartDeriv
#print axioms firstPeriodVeluChartPer
end Q484.MixedSlots
