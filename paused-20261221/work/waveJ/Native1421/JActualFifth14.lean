import JActualFourth1419
namespace Q484.Native1421

theorem fifth14Normalize {I G L : Type*} [Fintype I] [CommGroup G] [AddCommGroup L]
    (μ P : Subgroup G) (v : G →* Multiplicative ℚ) (f : G →* Multiplicative L)
    (hP : ∀ z ∈ P, f z = 1) (x : I → G)
    (lift : ∀ i, ∃ t ∈ P, v t = v (x i))
    (hx : ∀ n : I → ℤ, (∏ i, x i ^ n i) ∈ μ ⊔ P → n = 0) :
    ∃ u : I → v.ker, (∀ i, f (u i).val = f (x i)) ∧
      (∀ n : I → ℤ, (∏ i, (u i).val ^ n i) ∈ μ → n = 0) := by
  choose t ht hv using lift
  have hu : ∀ i, x i / t i ∈ v.ker := by
    intro i
    rw [MonoidHom.mem_ker, map_div, hv, div_eq_mul_inv, mul_inv_cancel]
  refine ⟨fun i => ⟨x i / t i, hu i⟩, ?_, fourth14Divide μ P x t ht hx⟩
  intro i
  change f (x i / t i) = f (x i)
  rw [map_div, hP _ (ht i), div_one]
end Q484.Native1421
