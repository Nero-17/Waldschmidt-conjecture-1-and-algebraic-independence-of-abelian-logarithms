import Q484.HeightDisk.YSeries
import Q484.HeightFull.ValuationSlopeGlobal
open scoped NumberField

namespace Q484.HeightDisk

variable {K : Type*} [NormedField K] [CharZero K]
variable (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

theorem torsion_norm {N : ℕ} (hN : ¬ p ∣ N) {z : K}
    (hz : ‖12 * (N : K)^3 * z‖ ≤ 1) : ‖z‖ ≤ (p : ℝ)^2 := by
  have hn : ‖(N : K)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hN)
  rw [norm_mul, norm_mul, norm_pow, hn, one_pow, mul_one, ← norm_mul] at hz
  have h := norm_b₂_div_twelve p (12 * z) hz
  rwa [mul_comm (12 : K), mul_div_cancel_right₀ _ (by norm_num : (12 : K) ≠ 0)] at h

theorem torsion_norm_xyz {N : ℕ} (hN : ¬ p ∣ N) {x y b : K}
    (hx : ‖12 * (N : K)^3 * x‖ ≤ 1) (hy : ‖12 * (N : K)^3 * y‖ ≤ 1)
    (hb : ‖12 * (N : K)^3 * b‖ ≤ 1) :
    ‖x‖ ≤ (p : ℝ)^2 ∧ ‖y‖ ≤ (p : ℝ)^2 ∧ ‖b‖ ≤ (p : ℝ)^2 :=
  ⟨torsion_norm p hN hx, torsion_norm p hN hy, torsion_norm p hN hb⟩

#print axioms torsion_norm_xyz
open Q484.Height
section
variable {F E G : Type} [NormedField F] [CharZero F] [NormedAlgebra ℚ_[p] F]
  [AddCommGroup E] [AddCommGroup G]

theorem torsion_corrected_mem (O : ValuationSubring F) (f : E → F)
    (add : ∀ a d, f (a+d) - (f a + f d) ∈ O)
    {N : ℕ} {a : E} (ha : N • a = 0) : (N : F) * f a ∈ O := by
  have zero : f 0 ∈ O := by
    change _ ∈ O.toSubring
    convert O.toSubring.neg_mem (add 0 0) using 1
    rw [zero_add]
    ring
  have step (n : ℕ) : f (n • a) - (n : F) * f a ∈ O := by
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      change _ ∈ O.toSubring
      rw [succ_nsmul, Nat.cast_succ]
      convert O.toSubring.add_mem (add (n • a) a) ih using 1
      ring
  have h := step N
  rw [ha] at h
  change _ ∈ O.toSubring
  convert O.toSubring.sub_mem zero h using 1
  ring

set_option maxHeartbeats 1800000 in
theorem torsion_initial_norm (O : ValuationSubring F) (bound : ∀ z ∈ O, ‖z‖ ≤ 1)
    {a₁ a₂ a₃ a₄ a₆ : F}
    (h₁ : a₁ ∈ O) (h₂ : a₂ ∈ O) (h₃ : a₃ ∈ O) (h₄ : a₄ ∈ O) (h₆ : a₆ ∈ O)
    (π : E →+ G) (onto : Function.Surjective π) (b : E → F) (m : G → G → F)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (m (π a) (π d) + a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (x y : G → F)
    (eqn : ∀ a, a ≠ 0 → (y a)^2+a₁*x a*y a+a₃*y a=(x a)^3+a₂*(x a)^2+a₄*x a+a₆)
    (xneg : ∀ a, a ≠ 0 → x (-a) = x a)
    (chord : ∀ a d, a ≠ 0 → d ≠ 0 → x a ≠ x d → m a d*(x a-x d)=y a-y d)
    (sq : ∀ a d, a ≠ 0 → d ≠ 0 → a+d ≠ 0 → (m a d)^2+a₁*m a d=x a+x d+x (a+d)+a₂)
    (yneg : ∀ a, a ≠ 0 → y (-a) = -y a-a₁*x a-a₃)
    (H : AddSubgroup G) {N : ℕ} (hN : ¬ p ∣ N)
    (free : ∀ s ∈ H, N • s = 0 → s = 0)
    (outside : ∀ s, s ≠ 0 → s ∉ H → x s ∈ O)
    {a : E} (ha : N • a = 0) (np : π a ≠ 0) :
    ‖x (π a) + (a₁^2 + 4*a₂)/12‖ ≤ (p : ℝ)^2 ∧
    ‖2*y (π a) + a₁*x (π a) + a₃‖ ≤ (p : ℝ)^2 ∧ ‖b a‖ ≤ (p : ℝ)^2 := by
  have hp : N • π a = 0 := by rw [← map_nsmul, ha, map_zero]
  have hx := outside _ np (outside_of_torsion H N free np hp)
  have hy := valuation_ordinate O h₁ h₂ h₃ h₄ h₆ (eqn _ np) hx
  have hb := torsion_corrected_mem O
    (fun d => b d - shiftedSlopeTerm O x y a₁ (π d))
    (valuation_corrected_add O h₁ h₂ h₃ h₄ h₆ π onto b m law axis x y eqn xneg chord sq yneg np hx)
    ha
  simp only [shiftedSlopeTerm, ite_eq_right np, slopeTerm, ite_eq_left hx, zero_add] at hb
  let R := O.toSubring
  have c (n : ℕ) : (n : F) ∈ R := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact R.zero_mem
    | succ n ih => rw [Nat.cast_succ]; exact R.add_mem ih R.one_mem
  have two : (2 : F) ∈ R := by simpa using c 2
  have four : (4 : F) ∈ R := by simpa using c 4
  have six : (6 : F) ∈ R := by simpa using c 6
  have twelve : (12 : F) ∈ R := by simpa using c 12
  have hn := R.pow_mem (c N) 3
  apply torsion_norm_xyz p hN
  · apply bound
    change _ ∈ R
    convert R.mul_mem hn (R.add_mem (R.mul_mem twelve hx)
      (R.add_mem (R.pow_mem h₁ 2) (R.mul_mem four h₂))) using 1
    ring
  · exact bound _ (R.mul_mem (R.mul_mem twelve hn)
      (R.add_mem (R.add_mem (R.mul_mem two hy) (R.mul_mem h₁ hx)) h₃))
  · apply bound
    change _ ∈ R
    convert R.add_mem (R.mul_mem (R.mul_mem twelve (R.pow_mem (c N) 2)) hb)
      (R.mul_mem (R.mul_mem six hn) h₁) using 1
    ring

#print axioms torsion_initial_norm
end
end Q484.HeightDisk
