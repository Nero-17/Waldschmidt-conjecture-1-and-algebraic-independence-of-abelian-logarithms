import Mathlib

namespace Q484.End48
open Module

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]
  [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) W]

theorem split_trace_dim (tr : V →ₗ[ZMod 2] W) (i : W →ₗ[ZMod 2] V)
    (hs : Function.RightInverse i tr) {m n : ℕ}
    (hv : finrank (ZMod 2) V = m + 2) (hw : finrank (ZMod 2) W = n + 2) :
    finrank (ZMod 2) (LinearMap.ker tr) = m - n := by
  have h := tr.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs.surjective, finrank_top] at h
  omega

theorem local_trace_dim (tr : V →ₗ[ZMod 2] W) (i : W →ₗ[ZMod 2] V)
    (hs : Function.RightInverse i tr)
    (hv : finrank (ZMod 2) V = 7) (hw : finrank (ZMod 2) W = 3) :
    finrank (ZMod 2) (LinearMap.ker tr) = 4 :=
  split_trace_dim tr i hs (m := 5) (n := 1) hv hw

#print axioms local_trace_dim
end Q484.End48
