import Q484.JointCrystal.ManyDirectionPolynomial
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix
variable {I K V : Type} [Fintype I] [DecidableEq I] [Field K] [NumberField K]
    {d D : ℕ} (h : Fin d ≃ Letter I) (lift : Option (Letter I) → V)
    (r : ℕ) (p : MvPolynomial (Empty ⊕ Slots I) ℚ) (a y : ManyNode I D)

theorem manyPhysicalDirection_pure_iff (x : V → K)
    (hx : ∀ j, x (lift j) = algebraMap ℚ K (manyDirectionPoint p a y j))
    (ψ : K →+* ℂ) (ha : manyGridValue p a ≠ 0) :
    (fun i => ψ (eval x (manyDirectionPolynomial h lift r K i))) =
      pureCoordinates (2*r) (manyDirection I ℂ ∘ h) ↔ manyGridValue p y = 0 := by
  rw [manyPhysicalDirection_eq h lift r p a y x hx ψ]
  change (fun i => manyReceivingJet r (manyNodeMatrix ℂ y) a
    (manyGridValue p y) (manyGridValue p a) (h ∘ i)) = _ ↔ _
  constructor
  · intro he
    have hh := congrFun he (fun _ => h.symm (none,0,0))
    have hw : h ∘ (fun _ : Fin (2*r) => h.symm (none,0,0)) = fun _ => (none,0,0) := by
      funext i
      simp

    rw [hw,many_scalar_receiving r _ a _ _ (manyNodeMatrix_det ℂ y)] at hh
    have ht : 1 - manyGridValue p y / manyGridValue p a = 1 := by
      refine hh.trans ?_
      simp [pureCoordinates,manyDirection,Matrix.one_apply,Function.comp_apply]
    exact (div_eq_zero_iff.mp (sub_eq_self.mp ht)).resolve_right ha
  · intro hz
    rw [manyReceivingJet_zero r _ a _ _ (manyNodeMatrix_det ℂ y) hz]
    rfl

#print axioms manyPhysicalDirection_pure_iff
end Q484.JointCrystal


