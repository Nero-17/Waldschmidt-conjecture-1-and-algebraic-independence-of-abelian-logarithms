import JQCMConvolution
open Finset
namespace Q484.JointCrystal
theorem cm_weighted_triangle {K F : Type*} [Field K] [NormedField F]
    (arch : K →+* ℂ) (loc : K →+* F)
    (a b c d : ℕ → K) (q : F)
    (h : ∀ n : ℕ,
      (∑ i ∈ range (n+1), arch (a i) * arch (b (n-i))) =
      ∑ i ∈ range (n+1), arch (c i) * arch (d (n-i))) :
    cm_triangle (fun i => loc (a i)*q^i) (fun i => loc (b i)*q^i) =
      cm_triangle (fun i => loc (c i)*q^i) (fun i => loc (d i)*q^i) := by
  apply cm_triangle_eq_of_coefficients
  intro n
  have hk : (∑ i ∈ range (n+1), a i * b (n-i)) =
      ∑ i ∈ range (n+1), c i * d (n-i) := by
    apply arch.injective
    simpa only [map_sum, map_mul] using h n
  have weight (u v : ℕ → K) :
      (∑ i ∈ range (n+1), (loc (u i) * q^i) * (loc (v (n-i)) * q^(n-i))) =
      loc (∑ i ∈ range (n+1), u i * v (n-i)) * q^n := by
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hin := mem_range.mp hi
    rw [map_mul, mul_mul_mul_comm, ← pow_add, show i + (n-i) = n by omega]
  rw [weight a b, weight c d, hk]
end Q484.JointCrystal
