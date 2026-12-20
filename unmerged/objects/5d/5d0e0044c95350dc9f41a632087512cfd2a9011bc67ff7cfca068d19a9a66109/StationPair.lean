import Q484.SingleCrystal.CyclicFrobenius

namespace Q484.Signed
open Module

theorem stationPair {K L W Mcr : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup W] [Module L W] [AddCommGroup Mcr] [Module L Mcr]
    (s : Basis (Fin 2) L W) (r : Basis (Fin 2) L Mcr) (eCmp : Mcr ≃ₗ[L] W)
    (d : K) (hd : d ≠ 0) (pair : W →ₗ[L] W →ₗ[L] L)
    (pω : pair (s 0) (s 0) = 0) (pη : pair (s 1) (s 1) = 0)
    (pωη : pair (s 0) (s 1) = algebraMap K L d)
    (pηω : pair (s 1) (s 0) = -algebraMap K L d)
    (hcup : pair (eCmp (r 0)) (eCmp (r 1)) = algebraMap K L d) :
    ∃ cup : W →ₗ[L] W →ₗ[L] L, (∀ x, cup x x = 0) ∧
      cup (s 0) (s 1) = 1 ∧ cup (eCmp (r 0)) (eCmp (r 1)) = 1 := by
  have hn : algebraMap K L d ≠ 0 := (map_ne_zero (algebraMap K L)).2 hd
  refine ⟨(algebraMap K L d)⁻¹ • pair, ?_, ?_, ?_⟩
  · intro x
    have hx := s.sum_repr x
    rw [Fin.sum_univ_two] at hx
    conv_lhs => rw [← hx]
    simp only [LinearMap.smul_apply, map_add, map_smul, LinearMap.add_apply,
      smul_eq_mul, pω, pη, pωη, pηω]
    ring
  · simp [LinearMap.smul_apply, pωη, hn]
  · simp [LinearMap.smul_apply, hcup, hn]

#print axioms stationPair
end Q484.Signed

