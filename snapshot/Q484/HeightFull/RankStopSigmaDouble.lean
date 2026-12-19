import Q484.HeightFull.SigmaPeriods

namespace Q484.Height

theorem rankStopSigmaDouble {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (odd : ∀ z, S (-z) = -S z)
    (w : ℤ × ℤ) (z : ℂ) (hz : S z ≠ 0) :
    S (z + Λ (w+w)) / S z = Complex.exp (quasi (w+w) * (Λ (w+w) / 2 + z)) := by
  obtain ⟨k,_,hs⟩ := h.shift w
  have hr := hs (-(z + Λ w))
  rw [show -(z + Λ w) + Λ w = -z by ring,odd,odd,mul_neg,neg_inj] at hr
  rw [div_eq_iff hz,map_add,map_add,← add_assoc,hs (z + Λ w)]
  conv_rhs => rw [hr]
  rw [← mul_assoc, mul_left_comm _ k, ← Complex.exp_add]
  rw [show (quasi w + quasi w) * ((Λ w + Λ w) / 2 + z) + quasi w * -(z + Λ w) =
    quasi w * (z + Λ w) by ring]

#print axioms rankStopSigmaDouble
end Q484.Height
