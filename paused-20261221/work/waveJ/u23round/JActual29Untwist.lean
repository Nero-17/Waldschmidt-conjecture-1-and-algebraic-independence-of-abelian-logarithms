import Q484.Crystal.ExceptionCommonFiber
namespace Q484.Crystal
theorem actual29_untwisted_degree {P Q R S : Type*}
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R] [AddCommGroup S]
    (p : ℕ) [Fact p.Prime] (source : P ≃+ R) (target : S ≃+ Q)
    (sep : R →+ S) [Finite sep.ker] (ss : ∀ x : P, p • x = 0 → x = 0) :
    Nat.Coprime p (Nat.card ((target.toAddMonoidHom.comp sep).comp source.toAddMonoidHom).ker) := by
  rw [exception_untwisted_kernel]
  refine exception_separable_degree p sep ?_ _ rfl
  intro x hx
  apply source.symm.injective
  rw [map_zero]
  apply ss
  rw [← map_nsmul, hx, map_zero]
end Q484.Crystal
