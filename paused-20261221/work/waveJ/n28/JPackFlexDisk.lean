import JPackFlexRoot
import JPackFlexInvariants
import JPackFlexIntegral
import JPackN28
namespace Q484.N28

theorem integral_j_two_initialized {K : Type*} [NormedField K] [CharZero K]
    [CompleteSpace K] [IsAlgClosed K]
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (a e : K) (ha : a ≠ 0) (ha1 : a ≠ 1)
    (hj : ‖256*(1-a+a^2)^3/(a^2*(a-1)^2)‖ ≤ 1) :
    ∃ u r s t : K, InitializedDisk a e u r s t := by
  obtain ⟨r,s,t,u,ht,hst,hs,hu,hu0⟩ := flex_parameters a ha ha1
  have hd : a^2*(a-1)^2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 (sub_ne_zero.mpr ha1))
  have he := flex_j a r s t u (256*(1-a+a^2)^3/(a^2*(a-1)^2)) ht hst hs hu hu0
    (by rw [mul_assoc,div_mul_cancel₀ _ hd])
  obtain ⟨hx,hunit⟩ := flex_integral ultra hp _ _ hj he
  refine ⟨u,r,s,t,initializedDiskAtTwo ultra hp a e u r s t ?_ ?_⟩
  · intro i
    fin_cases i
    · exact hx
    · change ‖(3*r-(1+a)-s^2)/u^2‖ ≤ 1
      rw [hs,sub_self,zero_div,norm_zero]
      exact zero_le_one
    · change ‖2*t/u^3‖ ≤ 1
      rw [← hu,div_self (pow_ne_zero 3 hu0),norm_one]
    · change ‖(3*r^2-2*(1+a)*r+a-2*s*t)/u^4‖ ≤ 1
      rw [hst,sub_self,zero_div,norm_zero]
      exact zero_le_one
    · change ‖(r*(r-1)*(r-a)-t^2)/u^6‖ ≤ 1
      rw [ht,sub_self,zero_div,norm_zero]
      exact zero_le_one
  · unfold longDisc
    rw [(flex_invariants a r s t u ht hst hs hu hu0).2]
    exact hunit

end Q484.N28
