import Q484.Crystal.ExceptionNeroFirstVeluKernelTransport

namespace Q484.Crystal.NeroFirstCopy

theorem firstVeluKernelErase {A B M : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup M] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (t : A ≃+ B) (f : A → M) (g : B → M)
    (h : ∀ x, x ≠ 0 → f x = g (t x)) :
    (∑ x ∈ Finset.univ.erase (0 : A), f x) =
      ∑ y ∈ Finset.univ.erase (0 : B), g y := by
  have eq : (∑ x ∈ Finset.univ.erase (0 : A), f x) =
      ∑ x ∈ Finset.univ.erase (0 : A), g (t x) := by
    exact Finset.sum_congr rfl (fun x hx => h x (Finset.mem_erase.mp hx).1)
  rw [eq]
  have left := Finset.sum_erase_add Finset.univ (fun x : A => g (t x)) (Finset.mem_univ 0)
  rw [map_zero] at left
  exact add_right_cancel (left.trans ((t.toEquiv.sum_comp g).trans
    (Finset.sum_erase_add Finset.univ g (Finset.mem_univ 0)).symm))

#print axioms firstVeluKernelErase
end Q484.Crystal.NeroFirstCopy
