import Q484.HeightFull.MarkedUnitRawLead
import Q484.HeightFull.MarkedUnitLocalNormalized
namespace Q484.Height.MarkedUnit
open Filter Topology
theorem rawNormalized {Λ η : ℤ × ℤ →+ ℂ} {S : ℂ → ℂ} (h : SigmaPeriods S Λ η)
    (fund : ∃ K : Set ℂ, IsCompact K ∧ ∀ w, ∃ z ∈ K, ∃ a, w = z + Λ a)
    (v q : ℂ) (n d : ℂ → ℂ)
    (hv : S v ≠ 0) (hq : S q ≠ 0) (hvq : S (v+q) ≠ 0)
    (hd : d 0 ≠ 0) (diff : DifferentiableAt ℂ d 0)
    (period : ∀ z a, n (z+Λ a) * d z = n z * d (z+Λ a))
    (den : ∀ z a, d z ≠ 0 → d (z+Λ a) ≠ 0)
    (dense : Dense {z | d z * sigmaRawNum S z v q ≠ 0})
    (loc : ∀ z, ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ U z ≠ 0 ∧ (z = 0 → U z = 1) ∧
      ∀ᶠ w in 𝓝 z, n w * sigmaRawDen S w v q = U w * (d w * sigmaRawNum S w v q)) :
    ∀ z, n z * sigmaRawDen S z v q = d z * sigmaRawNum S z v q := by
  obtain ⟨c,hc,_,lead⟩ := rawLead h v q (fun z => z * d 0) d hv hq hvq hd diff
    (zero_mul _) (by simpa using (hasDerivAt_id' (0 : ℂ)).mul_const (d 0))
  refine rawRigid h fund v q n d period den dense ?_ hc ?_ lead
  · intro z
    obtain ⟨U,a,_,_,e⟩ := loc z
    exact ⟨U,a,e⟩
  obtain ⟨U,a,_,axis,e⟩ := loc 0
  have der := (a.differentiableAt.hasDerivAt.mul lead)
  have zero : d 0 * sigmaRawNum S 0 v q = 0 := by simp [sigmaRawNum,h.zero]
  rw [zero,mul_zero,zero_add,axis rfl,one_mul] at der
  exact der.congr_of_eventuallyEq e
#print axioms rawNormalized
end Q484.Height.MarkedUnit
