import Q484.Crystal.ExceptionNeroThreeBase
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial
theorem exceptionSingleOriginN6 (k : Type) [Field k] [CharZero k]
    {K α ι : Type} [Field K] [Algebra k K]
    (M : α → ι → Frame K) (i : α) (e : Fin ({i} : Finset α).card ≃ ↥({i} : Finset α))
    (g : ι → Frame K) (spanG : Submodule.span K (Set.range g) = ⊤)
    (ha : ∀ d i j, g d i j ∈ Set.range (algebraMap k K))
    (X : Fin ({i} : Finset α).card → Frame K) (detX : ∀ r, (X r).det = 1)
    (inter : ∀ r d, g d * X r = X r * M (e r) d)
    (kernel : ∀ p : MvPolynomial (Slots (Fin ({i} : Finset α).card)) k, aeval (entries X) p = 0 ↔
      p ∈ Ideal.span (Set.range (manyDet (σ:=Fin ({i} : Finset α).card) k))) :
    3 ≤ Algebra.trdeg k (cmOperatorField k (M i)) := by
  have h := exceptionNeroThreeActual k M {i} e g spanG ha X detX inter kernel
  have hi : (⋃ j ∈ ({i} : Finset α), endoEntries M j) = endoEntries M i := by
    ext z
    simp
  rw [periodField, hi] at h
  have hc : ((3 * ({i} : Finset α).card : ℕ) : Cardinal) = 3 := by simp
  rw [hc] at h
  exact h.ge

#print axioms exceptionSingleOriginN6
end Q484.Crystal
