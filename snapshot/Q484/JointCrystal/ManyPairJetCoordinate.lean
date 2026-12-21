import Q484.Criterion.GramExponent
namespace Q484.JointCrystal
open Q484.Criterion
theorem manyPairJetCoordinate {I : Type} [Fintype I] [DecidableEq I] {n m bits e : ℕ}
    (A : Matrix I (Fin n) ℤ) (R : Matrix (Fin n) I ℤ) (h : R * A = 1)
    (ha : ∀ i j, |A i j| ≤ (2:ℤ)^bits) (hn : n ≤ Fintype.card I)
    (u : Fin n → ℂ) (x : I → ℂ)
    (hx : ‖x - (fun i => ∑ j, (A i j : ℂ) * u j)‖ ≤ ((2:ℝ)^(m^4))⁻¹)
    (hs : ‖x‖ ≤ (m:ℝ)^e)
    (hp : (2*Fintype.card I*Fintype.card I + 2*Fintype.card I + 1)*(bits+1) + (m*e+1) ≤ m^2) :
    ∀ j, ‖u j‖ ≤ (2:ℝ)^(m^2) := by
  have hu := gramCoordinatesExponent (bits:=bits) hn u x hs (by positivity : 0 ≤ ((2:ℝ)^(m^4))⁻¹)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
    (gram_coordinates A R h (2^bits) (by simpa using ha) u x _ hx)
  have h₁ : (m:ℝ) ≤ 2^m := by exact_mod_cast (show m ≤ 2^m from Nat.lt_two_pow_self.le)
  have h₂ : (m:ℝ)^e + 1 ≤ 2^(m*e+1) := by
    rw [pow_succ,pow_mul,mul_two]
    exact add_le_add (pow_le_pow_left₀ (by positivity) h₁ e)
      (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  intro j
  refine (hu j).trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans ?_)
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hp
#print axioms manyPairJetCoordinate
end Q484.JointCrystal
