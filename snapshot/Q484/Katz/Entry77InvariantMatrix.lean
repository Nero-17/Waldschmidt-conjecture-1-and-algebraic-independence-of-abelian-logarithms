import Q484.Katz.Entry77Invariants
import Q484.Katz.Entry77JetShort
namespace Q484.Katz
open Q484.CrystalFull
set_option maxHeartbeats 1800000

theorem entry77InvariantMatrix {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℚ R]
    (x α β c k : R)
    (ha : 3*(2*x*(x-1))*α = 1-2*x) (hb : (2*x*(x-1))*β = -1)
    (hc : 6*c = 4*(x^2-x+1)) (hk : 6*k = c*β) :
    (2*x*(x-1)) • !![α,β;-k,-α] = entry77JetJ R * entry77GaugeA x * entry77JetJ R := by
  have h3 : 3 * algebraMap ℚ R (1/3) = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using
      congrArg (algebraMap ℚ R) (show (3:ℚ)*(1/3) = 1 by norm_num)
  have hr : 3 * entry77GaugeR x = 1-2*x := by
    unfold entry77GaugeR
    linear_combination (1-2*x)*h3
  have hα : 2*x*(x-1)*α = entry77GaugeR x := by
    apply mul_left_cancel₀ (by norm_num : (3:R) ≠ 0)
    linear_combination ha - hr
  have hκ : 2*x*(x-1)*(-k) = -(x*(x-1)*algebraMap ℚ R (1/3) - entry77GaugeR x ^ 2) := by
    apply mul_left_cancel₀ (by norm_num : (36:R) ≠ 0)
    linear_combination -6*(2*x*(x-1))*hk - 6*c*hb + hc -
      4*(3*entry77GaugeR x+(1-2*x))*hr + 12*x*(x-1)*h3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [entry77JetJ,entry77GaugeA,Matrix.mul_apply,Fin.sum_univ_two,hα,hb] <;>
    simpa using hκ

attribute [local instance] powerSeriesCharZero

theorem entry77Invariants {σ F : Type*} {K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    (φ : F →+* K) (c : F)
    (h : (entry77LegA c ^ 3 - 27 * entry77LegB c ^ 2).eval 0 ≠ 0) :
    let r := jetStandardBase (σ:=σ) φ (entry77LegA c) (entry77LegB c) h
    let x := PowerSeries.C (φ c) + PowerSeries.X
    (2*x*(x-1)) • !![r.α,r.β;-r.k,-r.α] =
      entry77JetJ (PowerSeries K) * entry77GaugeA x * entry77JetJ (PowerSeries K) := by
  intro r x
  obtain ⟨ha,hb,hc⟩ := entry77LegRates (σ:=σ) φ c h
  exact entry77InvariantMatrix x r.α r.β r.c r.k ha hb hc r.hk

#print axioms entry77Invariants
end Q484.Katz
