import Q484.SingleCrystal.Frobenius
namespace Q484.JointCrystal
open Module
noncomputable section
variable {K M N : Type} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

def curveCompanion (F : Type) [Field F] (a : ℤ) (p : ℕ) : Matrix (Fin 2) (Fin 2) F :=
  !![0, -(p : F); 1, (a : F)]

set_option maxHeartbeats 1000000
def CurveFrobenius.of_cyclic (F : Type) [Field F] [Algebra F K]
    (r : Basis (Fin 2) K M) (s : Basis (Fin 2) K N)
    (e : M ≃ₗ[K] N) (f : M →ₗ[K] M) (v : N →ₗ[K] N)
    (a : ℤ) (p : ℕ)
    (comm : ∀ x, v (e x) = e (f x))
    (cyclic : f (r 0) = r 1)
    (ht : (LinearMap.toMatrix r r f).trace = (a : K))
    (hd : (LinearMap.toMatrix r r f).det = (p : K))
    (cup : N →ₗ[K] N →ₗ[K] K) (alt : ∀ x, cup x x = 0)
    (hs : cup (s 0) (s 1) = 1) (hr : cup (e (r 0)) (e (r 1)) = 1) :
    CurveFrobenius r s e f v (curveCompanion F a p) p where
  crystal := N
  reference := e
  target := id
  injective := Function.injective_id
  frob := v
  compare _ := rfl
  ref_frob x := (comm x).symm
  target_frob _ := rfl
  columns := by
    rw [Matrix.trace_fin_two] at ht
    rw [Matrix.det_fin_two] at hd
    simp [LinearMap.toMatrix_apply, cyclic] at ht hd
    intro j
    fin_cases j
    · simp [curveCompanion, Fin.sum_univ_two, cyclic]
    · have h := r.sum_repr (f (r 1))
      have h₀ : r.repr (f (r 1)) 0 = -(p : K) := by linear_combination -hd
      rw [Fin.sum_univ_two, h₀, ht] at h
      simpa [curveCompanion, Fin.sum_univ_two] using h.symm
  cup := cup
  alt := alt
  norm_target := hs
  norm_ref := hr
  a := a
  trace_eq := by simp [curveCompanion, Matrix.trace_fin_two]
  det_eq := by simp [curveCompanion, Matrix.det_fin_two]

#print axioms CurveFrobenius.of_cyclic
end
end Q484.JointCrystal
