import Q484.Crystal.ExceptionNeroFirstVeluKernelErase
import Q484.Crystal.ExceptionNeroFirstVeluManyBaseActual
import Q484.Crystal.ExceptionNeroFirstVeluKernelRep

namespace Q484.Crystal.NeroFirstCopy

theorem firstVeluKernelSumActual {D Z G H U V P L : Type*}
    [AddCommGroup D] [AddCommGroup Z] [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup P] [Field L] [Algebra L ℂ]
    (φ : D →+ Z) (base : G →+ H) (vc : U →+ V)
    [Fintype φ.ker] [Fintype base.ker] [DecidableEq φ.ker] [DecidableEq base.ker]
    (ι : D → U) (tx : U ≃+ P) (ex : ℂ →+ G) (proj : ℂ →+ P)
    (native : Finite vc.ker ∧ Nat.card vc.ker = Nat.card φ.ker ∧
      ∃ i : φ.ker ≃+ vc.ker, ∀ x, (i x).val = ι x.val)
    (e : base.ker ≃+ vc.ker)
    (he : ∀ x : base.ker, ∀ z, ex z = x.val → tx (e x).val = proj z)
    (h : base.ker → ℂ) (hh : ∀ t, ex (h t) = t.val)
    (X : φ.ker → L) (wp : ℂ → ℂ)
    (coord : ∀ x : φ.ker, x ≠ 0 → ∀ z, tx (ι x.val) = proj z →
      algebraMap L ℂ (X x) = wp z) :
    algebraMap L ℂ (∑ x ∈ Finset.univ.erase (0 : φ.ker), X x) =
      ∑ y ∈ Finset.univ.erase (0 : base.ker), wp (h y) := by
  obtain ⟨_,_,i,hi⟩ := native
  let t := i.trans e.symm
  rw [map_sum]
  refine firstVeluKernelErase t (fun x => algebraMap L ℂ (X x)) (fun y => wp (h y)) ?_
  intro x hx
  apply coord x hx
  have hz := he (t x) (h (t x)) (hh (t x))
  rw [show e (t x) = i x from e.apply_symm_apply (i x),hi] at hz
  exact hz

#print axioms firstVeluKernelSumActual
end Q484.Crystal.NeroFirstCopy
