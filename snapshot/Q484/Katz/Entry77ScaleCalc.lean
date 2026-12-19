import Q484.Katz.Entry77Gauge
namespace Q484.Katz
set_option maxHeartbeats 2000000

theorem entry77ScaleCalc {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℚ R]
    (x s u v α β c k : R) (inv : u*v = 1)
    (ha : 3*s*α = 1-2*x) (hb : s*β = -(v^2))
    (hc : 6*c = u^4 * 4*(x^2-x+1)) (hk : 6*k = c*β) :
    !![u,0;0,-v] * (s • !![α,β;-k,-α]) = entry77GaugeA x * !![u,0;0,-v] := by
  have h3 : 3 * algebraMap ℚ R (1/3) = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using
      congrArg (algebraMap ℚ R) (show (3:ℚ)*(1/3) = 1 by norm_num)
  have hr : 3 * entry77GaugeR x = 1-2*x := by
    unfold entry77GaugeR
    linear_combination (1-2*x)*h3
  have hα : s*α = entry77GaugeR x := by
    apply mul_left_cancel₀ (by norm_num : (3:R) ≠ 0)
    linear_combination ha - hr
  have hβ : u * (s*β) = -v := by
    rw [hb,mul_neg,sq,← mul_assoc,inv,one_mul]
  have hG : 36*(x*(x-1)*algebraMap ℚ R (1/3) - entry77GaugeR x ^ 2) = -4*(x^2-x+1) := by
    linear_combination -4*(3*entry77GaugeR x+(1-2*x))*hr + 12*x*(x-1)*h3
  have hκ : v * (s*k) = (x*(x-1)*algebraMap ℚ R (1/3) - entry77GaugeR x ^ 2)*u := by
    apply mul_left_cancel₀ (by norm_num : (36:R) ≠ 0)
    calc
      _ = v * (6*c) * (s*β) := by linear_combination 6*v*s*hk
      _ = -4*(x^2-x+1)*u := by
        rw [hc,hb]
        linear_combination -4*(x^2-x+1)*u*((u*v)^2+u*v+1)*inv
      _ = _ := by rw [← hG,mul_assoc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [entry77GaugeA,Matrix.mul_apply,Fin.sum_univ_two,hα,hβ,hκ] <;> ring

#print axioms entry77ScaleCalc
end Q484.Katz
