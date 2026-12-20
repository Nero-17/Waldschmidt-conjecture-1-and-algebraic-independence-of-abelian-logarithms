import Q484.HeightFull.SigmaExceptional

namespace Q484.Height.SigmaPeriods
variable {C : Type} [AddCommGroup C] {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
  (h : SigmaPeriods S Λ quasi) (u : ℂ →+ C)
  (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
  (zeroes : ∀ z, S z = 0 ↔ u z = 0) (odd : ∀ t, S (-t) = -S t)
  (L : Type) [Field L] [Algebra L ℂ]
include h exactness zeroes odd

theorem opposite_algebraic (z v w : ℂ) (hz : S z ≠ 0) (hw : S w ≠ 0)
    (hu : u (z+v) = 0)
    (double : ∀ t, (t = z ∨ t = v) → ∃ x : L, algebraMap L ℂ x = sigmaLead S (2*t) / S t ^ 4)
    (diff : ∃ x : L, S (w+z) * S (w-z) = algebraMap L ℂ x * S w ^ 2 * S z ^ 2) :
    ∃ x : L, algebraMap L ℂ x = sigmaMultiply S z v w := by
  have e : u v = u (-z) := by
    rw [map_neg]
    rw [map_add] at hu
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hu)
  have rep (t a : ℂ) (et : u a = u (-t)) (et' : u w = u t)
      (ht : S t ≠ 0) (tm : t = z ∨ t = v) :
      ∃ x : L, algebraMap L ℂ x = sigmaMultiply S t a w := by
    obtain ⟨x,hx⟩ := double t tm
    refine ⟨-x⁻¹,?_⟩
    rw [map_neg,map_inv₀,hx,h.mult_replace u exactness (rfl : u t = u t) et et',h.repeated t odd ht]
  by_cases e₁ : S (w-z) = 0
  · exact rep z v e (sub_eq_zero.mp ((map_sub u w z).symm.trans ((zeroes _).mp e₁))) hz (.inl rfl)
  by_cases e₂ : S (w+z) = 0
  · have ev : u w = u v := by
      rw [e,map_neg]
      exact eq_neg_of_add_eq_zero_left ((map_add u _ _).symm.trans ((zeroes _).mp e₂))
    have ez : u z = u (-v) := by rw [map_neg,e,map_neg,neg_neg]
    have hv : S v ≠ 0 := fun hv => hw ((zeroes _).mpr (ev.trans ((zeroes _).mp hv)))
    rw [h.swap z v w]
    exact rep v z ez ev hv (.inr rfl)
  obtain ⟨x,hx⟩ := diff
  refine ⟨-x⁻¹,?_⟩
  rw [h.mult_replace u exactness (rfl : u z = u z) e (rfl : u w = u w),
    h.opposite z w odd hz hw, sigmaLead,if_neg e₂,sigmaLead,if_neg e₁,hx,map_neg,map_inv₀]
  rw [mul_assoc,mul_comm (S z ^ 2),neg_div,← one_div (algebraMap L ℂ x),
    ← mul_div_mul_right 1 (algebraMap L ℂ x) (mul_ne_zero (pow_ne_zero 2 hw) (pow_ne_zero 2 hz)),
    one_mul]

theorem all_algebraic (z v w : ℂ)
    (double : ∀ t ∈ ({z,v,w} : Set ℂ), S t ≠ 0 →
      ∃ x : L, algebraMap L ℂ x = sigmaLead S (2*t) / S t ^ 4)
    (diff : ∀ t ∈ ({z,v,w} : Set ℂ), ∀ r ∈ ({z,v,w} : Set ℂ), S t ≠ 0 → S r ≠ 0 →
      ∃ x : L, S (r+t) * S (r-t) = algebraMap L ℂ x * S r ^ 2 * S t ^ 2)
    (generic : S z ≠ 0 → S v ≠ 0 → S w ≠ 0 → S (z+v) ≠ 0 → S (v+w) ≠ 0 →
      S (z+w) ≠ 0 → S (z+v+w) ≠ 0 → ∃ x : L, algebraMap L ℂ x = sigmaMultiply S z v w) :
    ∃ x : L, algebraMap L ℂ x = sigmaMultiply S z v w := by
  have zero (t a b : ℂ) (ht : S t = 0) : sigmaMultiply S t a b = 1 := by
    have et : u t = u 0 := ((zeroes t).mp ht).trans (map_zero u).symm
    rw [h.mult_replace u exactness et (rfl : u a = u a) (rfl : u b = u b),h.zero_first]
  by_cases hz : S z = 0
  · exact ⟨1,(map_one _).trans (zero _ _ _ hz).symm⟩
  by_cases hv : S v = 0
  · rw [h.swap]
    exact ⟨1,(map_one _).trans (zero _ _ _ hv).symm⟩
  by_cases hw : S w = 0
  · rw [← h.cycle w z v]
    exact ⟨1,(map_one _).trans (zero _ _ _ hw).symm⟩
  have pair (a b c : ℂ) (ha : a ∈ ({z,v,w} : Set ℂ)) (hb : b ∈ ({z,v,w} : Set ℂ))
      (hc : c ∈ ({z,v,w} : Set ℂ)) (sa : S a ≠ 0) (sb : S b ≠ 0) (sc : S c ≠ 0)
      (hab : S (a+b) = 0) : ∃ x : L, algebraMap L ℂ x = sigmaMultiply S a b c := by
    apply h.opposite_algebraic u exactness zeroes odd L a b c sa sc ((zeroes _).mp hab) _ (diff a ha c hc sa sc)
    rintro t (rfl|rfl)
    · exact double _ ha sa
    · exact double _ hb sb
  by_cases hzv : S (z+v) = 0
  · exact pair z v w (by simp) (by simp) (by simp) hz hv hw hzv
  by_cases hvw : S (v+w) = 0
  · rw [h.cycle]
    exact pair v w z (by simp) (by simp) (by simp) hv hw hz hvw
  by_cases hzw : S (z+w) = 0
  · rw [h.swap,h.cycle]
    exact pair z w v (by simp) (by simp) (by simp) hz hw hv hzw
  by_cases hsum : S (z+v+w) = 0
  · have eq : u w = u (-(z+v)) := by
      rw [map_neg]
      have he := (zeroes _).mp hsum
      rw [map_add] at he
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)
    rw [h.mult_replace u exactness (rfl : u z = u z) (rfl : u v = u v) eq,h.zero_total z v odd hz hv hzv]
    exact ⟨-1,by simp⟩
  exact generic hz hv hw hzv hvw hzw hsum

end Q484.Height.SigmaPeriods
