import Q484.HeightFull.RankArchTorusPower
namespace Q484.Height
open NormedSpace Q484.Mixed
variable {G : Type} [AddCommGroup G]
theorem rankArchTorusBase {K : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (n : ℕ) (gamma : K) (hg : ‖gamma‖ ≤ ((p:ℝ)^2)⁻¹)
    (R a : G) (good : G → Prop) (f : G → K) (ha : good a)
    (step : ∀ u, good u → good (R+u) ∧ f (R+u) = exp gamma * f u) :
    ∃ u, good u ∧ good (n • R+u) ∧ f (n • R+u) = exp ((n:K)*gamma) * f u := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hn : ‖(p:K)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap',Padic.norm_p]
  letI : NontriviallyNormedField K :=
    { ‹NormedField K› with non_trivial := ⟨(p:K)⁻¹,by rw [norm_inv,hn,inv_inv]; exact hp1⟩ }
  have hr : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hrp : ((p:ℝ)⁻¹)^(p-1) ≤ ‖(p:K)‖ := by
    rw [hn]
    exact pow_le_of_le_one (by positivity) hr.le (Nat.sub_ne_zero_of_lt hp.out.one_lt)
  have hv : ‖gamma‖ < (p:ℝ)⁻¹ := hg.trans_lt
    ((inv_lt_inv₀ (by positivity) (by positivity)).mpr (by rw [pow_two]; exact lt_mul_self hp1))
  have power := receiving_power hp.out (hn.trans_lt hr) (by positivity) hrp hv
    (show ¬ p ∣ 1 from hp.out.not_dvd_one) 1 (n:ℤ)
  simp only [Nat.cast_one,div_one,one_mul,Int.cast_natCast,zpow_natCast] at power
  have iter (k : ℕ) : good (k • R+a) ∧ f (k • R+a) = exp gamma ^ k * f a := by
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [succ_nsmul',add_assoc]
      obtain ⟨hu,he⟩ := step _ ih.1
      exact ⟨hu,by rw [he,ih.2,pow_succ',mul_assoc]⟩
  exact ⟨a,ha,(iter n).1,by rw [(iter n).2,power]⟩
#print axioms rankArchTorusBase
end Q484.Height
