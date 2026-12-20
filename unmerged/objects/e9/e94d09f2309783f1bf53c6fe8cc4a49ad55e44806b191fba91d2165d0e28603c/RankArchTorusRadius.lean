import Q484.HeightFull.RankArchTorusBase
namespace Q484.Height
open NormedSpace Q484.Mixed
variable {F G : Type} [Field F] [AddCommGroup G]
theorem rankArchTorusPowerRadius {K : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (N : ℕ) [NeZero N] (hpN : ¬ p ∣ N) (n : ℕ) (gamma : K)
    (hg : ‖gamma‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1))) (χ : G →+ Additive Kˣ) (R Q : G)
    (hQ : N • Q = R) (hR : ((χ R).toMul : K) = exp ((n:K) * gamma))
    (σ : F →+* K) (root : ZMod N ≃+ killedBy N (Additive Fˣ)) :
    ∃ a : ZMod N,
      ((χ Q).toMul : K) = σ ((root a).val.toMul : F) * exp ((n:K)*(1/N)*gamma) ∧
      ∀ r : ZMod N, ((χ (r.val • Q)).toMul : K) =
        σ ((root (r*a)).val.toMul : F) * exp ((n:K)*((r.val:K)/N)*gamma) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hn : ‖(p:K)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap',Padic.norm_p]
  letI : NontriviallyNormedField K :=
    { ‹NormedField K› with non_trivial := ⟨(p:K)⁻¹,by rw [norm_inv,hn,inv_inv]; exact hp1⟩ }
  have hr : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hrp : ((p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))^(p-1) ≤ ‖(p:K)‖ := by
    have hne : (p:ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
    rw [hn,← Real.rpow_mul_natCast (by positivity),Nat.cast_sub hp.out.one_lt.le,
      Nat.cast_one,div_mul_cancel₀ _ hne,Real.rpow_neg_one]
  have hv := hg

  let v := exp ((n:K)*(1/N)*gamma)
  have he (k : ℕ) : v^k = exp ((n:K)*((k:K)/N)*gamma) := by
    have h := receiving_power hp.out (hn.trans_lt hr) (by positivity) hrp hv hpN n (k:ℤ)
    rw [Int.cast_natCast,zpow_natCast] at h
    unfold v
    rw [show (n:K)*(1/N)*gamma = (n:K)/N*gamma by ring,h]
    congr 1
    ring
  have hn' : (N:K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have eq : v^N = ((χ Q).toMul : K)^N := by
    rw [he,div_self hn',mul_one,← hR,← hQ,map_nsmul]
    rfl
  have nz := (χ Q).toMul.ne_zero
  have nv : v ≠ 0 := fun hz => (pow_ne_zero N nz) (eq.symm.trans (by rw [hz,zero_pow (NeZero.ne N)]))
  obtain ⟨a,ha⟩ := rankArchRootLabel σ root (((χ Q).toMul : K)/v)
    (by rw [div_pow,eq,div_self (pow_ne_zero N nz)])
  have hq := (div_eq_iff nv).mp ha
  refine ⟨a,hq,?_⟩
  intro r
  rw [map_nsmul,← he]
  change ((χ Q).toMul : K)^r.val = _
  rw [hq,mul_pow,show r*a = r.val • a by rw [nsmul_eq_mul,ZMod.natCast_zmod_val],map_nsmul,← map_pow]
  rfl

#print axioms rankArchTorusPowerRadius
theorem rankArchTorusBaseRadius {K : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [IsUltrametricDist K] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (n : ℕ) (gamma : K) (hg : ‖gamma‖ < (p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))
    (R a : G) (good : G → Prop) (f : G → K) (ha : good a)
    (step : ∀ u, good u → good (R+u) ∧ f (R+u) = exp gamma * f u) :
    ∃ u, good u ∧ good (n • R+u) ∧ f (n • R+u) = exp ((n:K)*gamma) * f u := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have hn : ‖(p:K)‖ = (p:ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p,norm_algebraMap',Padic.norm_p]
  letI : NontriviallyNormedField K :=
    { ‹NormedField K› with non_trivial := ⟨(p:K)⁻¹,by rw [norm_inv,hn,inv_inv]; exact hp1⟩ }
  have hr : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hrp : ((p:ℝ)^(-(1:ℝ)/((p:ℝ)-1)))^(p-1) ≤ ‖(p:K)‖ := by
    have hne : (p:ℝ)-1 ≠ 0 := ne_of_gt (sub_pos.mpr hp1)
    rw [hn,← Real.rpow_mul_natCast (by positivity),Nat.cast_sub hp.out.one_lt.le,
      Nat.cast_one,div_mul_cancel₀ _ hne,Real.rpow_neg_one]
  have hv := hg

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
#print axioms rankArchTorusBaseRadius
end Q484.Height

