import Q484.HeightFull.VectorDiskDivision
namespace Q484.HeightDisk
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
variable {G E : Type} [AddCommGroup G] [AddCommGroup E]
set_option maxHeartbeats 1200000

theorem rankArchVectorDiskInt (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (H : AddSubgroup G) (e : parameterDisk p K ≃+ H) (π : E →+ G)
    (b : E → K) (ζ : parameterDisk p K → K) (ζ₀ : ζ 0 = 0)
    (slope : G → G → K)
    (law : ∀ P Q, b (P+Q) = b P + b Q - slope (π P) (π Q))
    (zlaw : ∀ u v, ζ (u+v) = ζ u + ζ v + slope (e u).val (e v).val)
    (N : ℕ) (cop : ¬ p ∣ N) (R Y P : E) (m : ℤ)
    (kill : N • R = 0) (div : N • Y = m • P)
    (q r : parameterDisk p K) (hq : π (Y-R) = (e q).val) (hr : π P = (e r).val)
    (small : ‖b P + ζ r‖ ≤ ((p:ℝ)^6)⁻¹) :
    ∃ v : K, ‖v‖ ≤ ((p:ℝ)^6)⁻¹ ∧ (N:K)*v = (m:K)*(b P + ζ r) ∧
      b Y = b R + v - ζ q - slope (π R) (e q).val := by
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,natCast_zsmul] at div
    rw [Int.ofNat_eq_natCast,Int.cast_natCast]
    exact vectorDiskDivision p H e π b ζ ζ₀ slope law zlaw N cop R Y P n kill div q r hq hr small
  | negSucc n =>
    have en : Int.negSucc n = -((n+1 : ℕ) : ℤ) := by omega
    have hr' : π (-P) = (e (-r)).val := by rw [map_neg,hr,map_neg,AddSubgroup.coe_neg]
    have zero : b 0 = 0 := by
      have he := law 0 0
      have hz := zlaw 0 0
      simp only [map_zero,zero_add,AddSubgroup.coe_zero,ζ₀] at he hz
      linear_combination -hz - he
    have neg : b (-P) + ζ (-r) = -(b P + ζ r) := by
      have he := law P (-P)
      have hz := zlaw r (-r)
      rw [add_neg_cancel,zero,hr,hr'] at he
      rw [add_neg_cancel,ζ₀] at hz
      linear_combination -he - hz
    have div' : N • Y = (n+1) • (-P) := by
      rw [div,en,neg_smul,natCast_zsmul,smul_neg]
    have hs : ‖b (-P) + ζ (-r)‖ ≤ ((p:ℝ)^6)⁻¹ := by rwa [neg,norm_neg]
    obtain ⟨v,hv,eq,h⟩ := vectorDiskDivision p H e π b ζ ζ₀ slope law zlaw N cop R Y
      (-P) (n+1) kill div' q (-r) hq hr' hs
    refine ⟨v,hv,?_,h⟩
    rw [eq,neg,en,Int.cast_neg,Int.cast_natCast,neg_mul,mul_neg]

#print axioms rankArchVectorDiskInt
end Q484.HeightDisk

