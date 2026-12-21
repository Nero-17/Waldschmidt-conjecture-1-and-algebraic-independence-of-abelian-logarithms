import Q484.MixedSlots.FirstVeluTraceLimit
import Q484.HeightFull.DivisionDistributionZero

namespace Q484.Crystal.NeroFirstCopy
open Filter Topology Q484.Height Q484.HeightGrid

theorem firstVeluDiscOrigin {S A X Y Z : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}
    (p : SigmaPeriods S Λ η) (d : SlopeDisc S A X Y Z ⊤) :
    Tendsto (fun z => Z z - 1 / z) (𝓝[≠] 0) (𝓝 0) := by
  have hs : Tendsto (fun z => S z / z) (𝓝[≠] 0) (𝓝 1) := by
    apply (hasDerivAt_iff_tendsto_slope.mp d.one).congr'
    exact Eventually.of_forall fun z => by simp [slope_def_field,d.zero]
  have ht : Tendsto (fun z => deriv S z / S z - z⁻¹) (𝓝[≠] 0)
      (𝓝 (deriv S 0 / S 0 - (0 : ℂ)⁻¹)) :=
    (p.regular_zeta_zero (fun z => d.odd z trivial)).continuousAt.continuousWithinAt
  simp only [d.zero, div_zero, inv_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [hs.eventually_ne one_ne_zero] with z hz
  have ne : S z ≠ 0 := fun e => hz (by simp [e])
  rw [(d.ds z trivial ne).deriv, mul_div_cancel_right₀ _ ne, one_div]

theorem firstVeluDiscLimit {ι : Type*} [Fintype ι] [Zero ι] [DecidableEq ι]
    {S A X Y Z T B U V W : ℂ → ℂ} {Λ η Λ' η' : ℤ × ℤ →+ ℂ}
    (p : SigmaPeriods S Λ η) (d : SlopeDisc S A X Y Z ⊤)
    (q : SigmaPeriods T Λ' η') (e : SlopeDisc T B U V W ⊤)
    (zeroes : ∀ z, S z = 0 ↔ z ∈ Set.range Λ)
    (h : ι → ℂ) (h0 : h 0 = 0) (off : ∀ i, i ≠ 0 → h i ∉ Set.range Λ)
    (a C : ℂ) (ha : a ≠ 0) :
    Tendsto (fun z => W (a*z) - ((∑ i, Z (z + h i)) -
      (∑ i ∈ Finset.univ.erase 0, Z (h i)) + C*z) / a) (𝓝[≠] 0) (𝓝 0) := by
  exact firstVeluTraceLimit Z W h h0 a C ha (firstVeluDiscOrigin p d)
    (firstVeluDiscOrigin q e) (fun i hi =>
      (d.dz _ trivial (mt (zeroes _).mp (off i hi))).continuousAt)

#print axioms firstVeluDiscOrigin
#print axioms firstVeluDiscLimit
end Q484.Crystal.NeroFirstCopy
