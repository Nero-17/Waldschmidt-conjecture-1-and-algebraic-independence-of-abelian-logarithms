import Q484.HeightFull.MarkedUnitDivisorRigid
import Q484.HeightFull.MarkedUnitGlueRatio
import Q484.HeightFull.MarkedUnitRawPeriod
namespace Q484.Height.MarkedUnit
open Filter Topology
theorem rawRigid {Λ η : ℤ × ℤ →+ ℂ} {S : ℂ → ℂ} (h : SigmaPeriods S Λ η)
    (fund : ∃ K : Set ℂ, IsCompact K ∧ ∀ w, ∃ z ∈ K, ∃ a, w = z + Λ a)
    (v q : ℂ) (n d : ℂ → ℂ)
    (period : ∀ z a, n (z+Λ a) * d z = n z * d (z+Λ a))
    (den : ∀ z a, d z ≠ 0 → d (z+Λ a) ≠ 0)
    (dense : Dense {z | d z * sigmaRawNum S z v q ≠ 0})
    (loc : ∀ z, ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ ∀ᶠ w in 𝓝 z,
      n w * sigmaRawDen S w v q = U w * (d w * sigmaRawNum S w v q))
    {c : ℂ} (hc : c ≠ 0)
    (lead : HasDerivAt (fun z => n z * sigmaRawDen S z v q) c 0)
    (lead' : HasDerivAt (fun z => d z * sigmaRawNum S z v q) c 0) :
    ∀ z, n z * sigmaRawDen S z v q = d z * sigmaRawNum S z v q := by
  obtain ⟨U,hu,ratio⟩ := glueRatio (fun z => n z * sigmaRawDen S z v q)
    (fun z => d z * sigmaRawNum S z v q) dense loc
  refine divisorRigid fund _ _ U dense hu ratio ?_ ?_ hc lead lead' ?_
  · intro z a
    dsimp only
    obtain ⟨k,_,e,f⟩ := h.raw_period z v q a
    rw [e,f]
    linear_combination k * sigmaRawNum S z v q * sigmaRawDen S z v q * period z a
  · intro z a hz
    obtain ⟨k,hk,e,_⟩ := h.raw_period z v q a
    dsimp only at hz ⊢
    rw [e]
    exact mul_ne_zero (den z a (left_ne_zero_of_mul hz)) (mul_ne_zero hk (right_ne_zero_of_mul hz))
  · simp [sigmaRawNum,h.zero]

#print axioms rawRigid
end Q484.Height.MarkedUnit
