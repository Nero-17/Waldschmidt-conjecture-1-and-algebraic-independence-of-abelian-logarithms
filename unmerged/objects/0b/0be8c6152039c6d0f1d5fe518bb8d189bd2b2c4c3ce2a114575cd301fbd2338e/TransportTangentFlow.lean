import Q484.CrystalFull.TransportTangent

namespace Q484.Crystal
variable {K S : Type*} [CommRing K] [CommRing S] [IsDomain S] [CharZero S] [Algebra K S]
set_option maxHeartbeats 2500000

theorem transport_tangent_flow (δ : Derivation K S S)
    (A B X Y b α β H k l : S)
    (curve : Y^2 = 4*X^3-A*X-B)
    (hH : 2*H = 12*X^2-A) (hk : 12*k = A*β) (hl : 2*l = β)
    (hX : δ X = β*Y*b-2*β*X^2-2*α*X+4*k)
    (hY : δ Y = β*H*b-(3*α+3*β*X)*Y)
    (hA : δ A = -4*α*A-6*β*B)
    (L : Matrix (Fin 2) (Fin 2) S)
    (flow : L.map δ = !![α,β;-k,-α] * L) :
    let J := !![Y,0; H,0; X,1]
    let D := !![-4*β*X-2*α, β*b, β*Y;
      12*β*X*b-3*β*Y, -3*α-3*β*X, β*H; β*b, -l, β*X-α]
    (J * L).map δ = D * (J * L) := by
  intro J D
  have dH : δ H = 12*X*δ X+2*α*A+3*β*B := by
    have eq := congrArg δ hH
    have dn (n : ℕ) : δ (n:S) = 0 := by
      simpa only [map_natCast] using δ.map_algebraMap (n:K)
    rw [sq,Derivation.leibniz,map_sub,Derivation.leibniz,Derivation.leibniz,
      show δ 2 = 0 by simpa using dn 2,show δ 12 = 0 by simpa using dn 12,hA] at eq
    simp only [smul_eq_mul,mul_zero,add_zero] at eq
    apply mul_left_cancel₀ (show (2:S) ≠ 0 by norm_num)
    linear_combination eq
  have comp : J.map δ + J * !![α,β;-k,-α] = D * J := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [J,D,Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_succ,dH,hY,hX] <;>
      try ring
    · apply mul_left_cancel₀ (show (2:S) ≠ 0 by norm_num)
      linear_combination 6*β*curve + (4*α+2*β*X)*hH + 8*X*hk
    · apply mul_left_cancel₀ (show (4:S) ≠ 0 by norm_num)
      linear_combination 2*l*hH + (12*X^2-A)*hl + hk
  have leib : (J * L).map δ = J.map δ * L + J * L.map δ := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply,Matrix.mul_apply,Matrix.add_apply,map_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm (L k j),add_comm]
  rw [leib,flow,← Matrix.mul_assoc,← Matrix.add_mul,comp,Matrix.mul_assoc]

end Q484.Crystal

