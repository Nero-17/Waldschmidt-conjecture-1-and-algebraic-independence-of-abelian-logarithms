import Q484.HeightFull.LongDivision
namespace Q484.HeightDisk
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
variable {G E : Type} [AddCommGroup G] [AddCommGroup E]
set_option maxHeartbeats 1200000

theorem vectorDiskDivision (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (H : AddSubgroup G) (e : parameterDisk p K ≃+ H) (π : E →+ G)
    (b : E → K) (ζ : parameterDisk p K → K) (ζ₀ : ζ 0 = 0)
    (slope : G → G → K)
    (law : ∀ P Q, b (P+Q) = b P + b Q - slope (π P) (π Q))
    (zlaw : ∀ u v, ζ (u+v) = ζ u + ζ v + slope (e u).val (e v).val)
    (N : ℕ) (cop : ¬ p ∣ N) (R Y P : E) (m : ℕ)
    (kill : N • R = 0) (div : N • Y = m • P)
    (q r : parameterDisk p K) (hq : π (Y-R) = (e q).val) (hr : π P = (e r).val)
    (small : ‖b P + ζ r‖ ≤ ((p:ℝ)^6)⁻¹) :
    ∃ v : K, ‖v‖ ≤ ((p:ℝ)^6)⁻¹ ∧ (N:K)*v = (m:K)*(b P + ζ r) ∧
      b Y = b R + v - ζ q - slope (π R) (e q).val := by
  have mult (a : E) (t : parameterDisk p K) (ht : π a = (e t).val) (n : ℕ) :
      b (n • a) + ζ (n • t) = (n:K) * (b a + ζ t) := by
    induction n with
    | zero =>
      have he := law 0 0
      have hz := zlaw 0 0
      simp only [map_zero,zero_add,AddSubgroup.coe_zero,ζ₀] at he hz
      simp only [zero_smul,ζ₀,Nat.cast_zero,zero_mul]
      linear_combination -hz - he
    | succ n ih =>
      rw [succ_nsmul,succ_nsmul,law,zlaw,map_nsmul,ht,map_nsmul,AddSubgroup.coe_nsmul,Nat.cast_succ]
      linear_combination ih
  have eq : N • (Y-R) = m • P := by rw [smul_sub,div,kill,sub_zero]
  have et : N • q = m • r := by
    apply e.injective
    apply Subtype.ext
    rw [map_nsmul,map_nsmul,AddSubgroup.coe_nsmul,AddSubgroup.coe_nsmul,← hq,← hr,
      ← map_nsmul,← map_nsmul,eq]
  have ev := (mult (Y-R) q hq N).symm
  rw [eq,et,mult P r hr] at ev
  refine ⟨b (Y-R)+ζ q,?_,ev,?_⟩
  · have hu : ‖(N:K)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] K) N,norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr cop)
    have hv := congrArg norm ev
    rw [norm_mul,hu,one_mul,norm_mul] at hv
    rw [hv]
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K m)).trans small
  · have h := law R (Y-R)
    rw [add_sub_cancel,hq] at h
    linear_combination h
#print axioms vectorDiskDivision
end Q484.HeightDisk
