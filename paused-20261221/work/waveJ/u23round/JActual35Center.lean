import Mathlib
namespace Q484.Main
theorem actual35_center {K V U : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
    (dj : U →ₗ[K] V) (R q q' : V) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : b • q - a • q' ∈ LinearMap.range dj) :
    {x : V | x - (R - (a : K)⁻¹ • q) ∈ LinearMap.range dj} =
    {x : V | x - (R - (b : K)⁻¹ • q') ∈ LinearMap.range dj} := by
  have haK : (a : K) ≠ 0 := by exact_mod_cast ha.ne'
  have hbK : (b : K) ≠ 0 := by exact_mod_cast hb.ne'
  have hK : (b : K) • q - (a : K) • q' ∈ LinearMap.range dj := by
    simpa only [Nat.cast_smul_eq_nsmul] using h
  have hd : (R - (a : K)⁻¹ • q) - (R - (b : K)⁻¹ • q') ∈ LinearMap.range dj := by
    have he : (R - (a : K)⁻¹ • q) - (R - (b : K)⁻¹ • q') =
        -(((a : K) * (b : K))⁻¹ • ((b : K) • q - (a : K) • q')) := by
      rw [smul_sub, ← mul_smul, ← mul_smul]
      rw [show ((a : K) * (b : K))⁻¹ * (b : K) = (a : K)⁻¹ by field_simp,
        show ((a : K) * (b : K))⁻¹ * (a : K) = (b : K)⁻¹ by field_simp]
      abel
    rw [he]
    exact (LinearMap.range dj).neg_mem ((LinearMap.range dj).smul_mem _ hK)
  ext x
  simp only [Set.mem_setOf_eq]
  constructor
  · intro hx
    simpa only [sub_add_sub_cancel] using (LinearMap.range dj).add_mem hx hd
  · intro hx
    have hr := (LinearMap.range dj).neg_mem hd
    rw [neg_sub] at hr
    simpa only [sub_add_sub_cancel] using (LinearMap.range dj).add_mem hx hr
end Q484.Main
