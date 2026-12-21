import Mathlib
namespace Q484.End48
variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

theorem degree_five_trace_split (tr : V →ₗ[ZMod 2] W) (i : W →ₗ[ZMod 2] V)
    (degree : ∀ x : W, tr (i x) = (5 : ℕ) • x) :
    Function.RightInverse i tr := by
  intro x
  rw [degree, ← Nat.cast_smul_eq_nsmul (ZMod 2),
    show ((5 : ℕ) : ZMod 2) = 1 by decide, one_smul]

theorem trace_polynomial_on_kernel (tr : V →ₗ[ZMod 2] W) (i : W →ₗ[ZMod 2] V)
    (T : Module.End (ZMod 2) V)
    (conjugates : ∀ x : V, i (tr x) =
      x + T x + T (T x) + T (T (T x)) + T (T (T (T x))))
    {x : V} (hx : x ∈ LinearMap.ker tr) :
    x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0 := by
  rw [← conjugates, LinearMap.mem_ker.mp hx, map_zero]

#print axioms degree_five_trace_split
#print axioms trace_polynomial_on_kernel
end Q484.End48
