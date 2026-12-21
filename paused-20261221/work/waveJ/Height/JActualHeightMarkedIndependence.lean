import JActualHeightMarkedMultiple
namespace Q484.Height
open scoped BigOperators
theorem actualMarkedIndependence {G I : Type*} [AddCommGroup G] [Fintype I]
    (P : I → G) (T : AddSubgroup G)
    (ind : ∀ c : I → ℤ, (∑ i, c i • P i) ∈ T → ∀ i, c i = 0)
    (n : ℕ) (hn : 0 < n) :
    (∀ c : I → ℤ, (∑ i, c i • (n • P i)) ∈ T → ∀ i, c i = 0) ∧
    ∀ i j, n • P i + n • P j ≠ 0 := by
  classical
  have hi (c : I → ℤ) (hc : (∑ i, c i • (n • P i)) ∈ T) (i : I) : c i = 0 := by
    have e := ind (fun j => c j * (n : ℤ)) (by simpa only [mul_smul, natCast_zsmul] using hc) i
    exact (mul_eq_zero.mp e).resolve_right (Int.natCast_ne_zero.mpr hn.ne')
  refine ⟨hi,?_⟩
  intro i j he
  have h := hi (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) (by
    simpa [add_smul, Finset.sum_add_distrib, ite_smul, he] using T.zero_mem) i
  by_cases e : i = j <;> simp [e] at h
end Q484.Height
