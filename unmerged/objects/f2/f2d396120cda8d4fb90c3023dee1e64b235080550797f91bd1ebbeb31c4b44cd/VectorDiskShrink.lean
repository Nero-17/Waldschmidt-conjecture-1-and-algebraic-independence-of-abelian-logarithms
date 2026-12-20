import Q484.HeightFull.VectorDiskDivision
import Q484.HeightFull.DiskShrink
namespace Q484.HeightDisk
variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
variable {G E : Type} [AddCommGroup G] [AddCommGroup E]
set_option maxHeartbeats 1200000

open Filter in
theorem vectorDiskShrinkFamily {I : Type} [Finite I] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (H : AddSubgroup G) (e : parameterDisk p K ≃+ H) (π : E →+ G)
    (b : E → K) (ζ : parameterDisk p K → K) (ζ₀ : ζ 0 = 0)
    (slope : G → G → K)
    (law : ∀ P Q, b (P+Q) = b P + b Q - slope (π P) (π Q))
    (zlaw : ∀ u v, ζ (u+v) = ζ u + ζ v + slope (e u).val (e v).val)
    (P : I → E) (u : I → parameterDisk p K) (hu : ∀ i, π (P i) = (e (u i)).val)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop,
      (∀ i, π ((p^k : ℕ) • P i) = (e ((p^k : ℕ) • u i)).val ∧
        ‖(((p^k : ℕ) • u i).val : K)‖ ≤ min r ((p:ℝ)^6)⁻¹ ∧
        ‖b ((p^k : ℕ) • P i) + ζ ((p^k : ℕ) • u i)‖ ≤ min r ((p:ℝ)^6)⁻¹) ∧
      ∀ N : ℕ, ¬ p ∣ N → Nat.Coprime (p^k) N ∧ IsUnit (((p^k : ℕ) : ZMod N)) := by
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
  filter_upwards [diskShrink p (fun i => (u i).val) hr,
    diskShrink p (fun i => b (P i) + ζ (u i)) hr] with k hk hb
  refine ⟨fun i => ⟨?_,?_,?_⟩,hk.2⟩
  · rw [map_nsmul,hu,map_nsmul,AddSubgroup.coe_nsmul]
  · rw [AddSubgroup.coe_nsmul]
    exact hk.1 i
  · rw [mult _ _ (hu i),← nsmul_eq_mul]
    exact hb.1 i
#print axioms vectorDiskShrinkFamily
end Q484.HeightDisk

