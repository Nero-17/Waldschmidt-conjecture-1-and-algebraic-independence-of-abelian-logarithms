import Q484.HeightFull.RankStopSigmaParity
import Q484.HeightFull.RankStopSigmaDouble
import Q484.HeightFull.RankStandardSigma
import Q484.HeightFull.VectorArchPeriods
import Q484.HeightFull.ActionArchSigma
namespace Q484.Height
open Q484.HeightFull Q484.Crystal
set_option maxHeartbeats 1800000

theorem rankStopSigmaOfArch (source : ActionArchSigma) : rankSigmaSource := by
  rintro ⟨a,b,hi⟩
  let p : PeriodPair := ⟨a,b,hi⟩
  obtain ⟨S,diff,odd,lim,zeros,_,shift⟩ := source p
  have one := actionArchOne ((zeros 0).mpr (zero_mem _)) lim
  have sh (c : ℂ) (hc : c = p.ω₁ ∨ c = p.ω₂) :
      ∀ z, S (z+c) = -Complex.exp (2*tracePeriodZeta p (c/2)*(z+c/2)) * S z := by
    have mul : 2*(c/2) = c := by ring
    have h := actionArchShift S (c/2) (tracePeriodZeta p (c/2)) (shift _ (by rw [mul]; exact hc))
    rwa [mul] at h
  obtain ⟨hs,lat⟩ := vectorSigmaBasis a b _ _ hi diff one zeros
    (sh a (.inl rfl)) (sh b (.inr rfl))
  refine ⟨S,vectorLatticeMap a b,vectorLatticeMap (2*tracePeriodZeta p (a/2)) (2*tracePeriodZeta p (b/2)),diff,one,odd,zeros,fun z hz => hs.simple z ((zeros z).mpr hz),lat,?_⟩
  intro v z hz
  have hn := mt (zeros z).mp hz
  rw [rankStopSigmaParity]
  split
  · rename_i he
    obtain ⟨w,rfl⟩ := he
    rw [one_mul]
    exact rankStopSigmaDouble hs odd w z hn
  rename_i he
  let Λ := vectorLatticeMap a b
  let η := vectorLatticeMap (2*tracePeriodZeta p (a/2)) (2*tracePeriodZeta p (b/2))
  have half : S (Λ v / 2) ≠ 0 := by
    intro h
    obtain ⟨w,hw⟩ := (lat _).mp ((zeros _).mp h)
    exact he ⟨w, vectorLatticeMap_injective a b hi (by rw [map_add,hw]; change Λ v / 2 + Λ v / 2 = Λ v; ring)⟩
  obtain ⟨k,hk,H⟩ := hs.shift v
  change ∀ x, S (x + Λ v) = k * Complex.exp (η v * x) * S x at H
  have H0 := H (-(Λ v / 2))
  rw [show -(Λ v / 2) + Λ v = Λ v / 2 by ring,odd,mul_neg,mul_neg,Complex.exp_neg] at H0
  have key : k = -Complex.exp (η v * (Λ v / 2)) := by
    have e : k * (Complex.exp (η v * (Λ v / 2)))⁻¹ = -1 := by
      apply mul_right_cancel₀ half
      linear_combination H0
    exact (mul_inv_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).mp e |>.trans (neg_one_mul _)
  change S (z + Λ v) / S z = -1 * Complex.exp (η v * (Λ v / 2 + z))
  rw [div_eq_iff hn,H,key,mul_add,Complex.exp_add]
  ring

#print axioms rankStopSigmaOfArch
end Q484.Height
