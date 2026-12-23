import Mathlib.LinearAlgebra.Dual.Lemmas
namespace Q484.OneEquation
open Module

theorem n12_kernel {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) [FiniteDimensional K W] (Φ : Module.Dual K V)
    (h : ∃ x ∈ W, Φ x ≠ 0) :
    finrank K ↥(W ⊓ LinearMap.ker Φ) + 1 = finrank K W := by
  have hn : Φ.comp W.subtype ≠ 0 := by
    obtain ⟨x,hx,hne⟩ := h
    intro he
    exact hne (DFunLike.congr_fun he (⟨x,hx⟩ : W))
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  have hm := (Submodule.equivMapOfInjective W.subtype W.subtype_injective
    (LinearMap.ker (Φ.comp W.subtype))).finrank_eq
  rw [LinearMap.ker_comp, Submodule.map_comap_subtype] at hm
  rw [LinearMap.ker_comp] at hd
  exact (congrArg (fun n : ℕ => n + 1) hm.symm).trans hd
#print axioms n12_kernel
end Q484.OneEquation
