import Q484.JointCrystal.ManyDirectionNodeTrue
import Q484.JointCrystal.ManyArithmeticPolynomial
import Q484.JointCrystal.ManyArithmeticScalar
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial
variable {I K V E : Type} [Fintype I] [DecidableEq I] [Field K] [NumberField K]
    [Field E] [CharZero E] {d D : ℕ} (h : Fin d ≃ Letter I) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots I) ℚ) (a : ManyNode I D)
    (lift : I × Fin 5 → V)

theorem manyReceivingJet_pure_iff (B : I → Frame E) (hb : ∀ i, (B i).det = 1)
    (anchor : I → Fin 5 → ℕ) (ha : manyAnchorValue p anchor ≠ 0) (hy : manyNodeNat a = anchor) :
    manyReceivingJet r B a (aeval (manyEntries Empty.elim B) p) (manyGridValueOver E p a) =
      pureCoordinates (2*r) (manyDirection I E) ↔ aeval (manyEntries Empty.elim B) p = 0 := by
  constructor
  · intro he
    have hh := congrFun he (fun _ => (none,0,0))
    rw [many_scalar_receiving r B a _ _ hb] at hh
    have ht : 1 - aeval (manyEntries Empty.elim B) p / manyGridValueOver E p a = 1 := by
      refine hh.trans ?_
      simp [pureCoordinates,manyDirection,Matrix.one_apply]
    refine (div_eq_zero_iff.mp (sub_eq_self.mp ht)).resolve_right ?_
    apply (manyGridValueOver_ne_zero_iff E p a).mpr
    rw [manyGridValue_anchor, hy]
    exact ha
  · exact manyReceivingJet_zero r B a _ _ hb

theorem manyDirectionNodePure (B : I → Frame E) (hb : ∀ i, (B i).det = 1)
    (anchor : I → Fin 5 → ℕ) (ha : manyAnchorValue p anchor ≠ 0) (hy : manyNodeNat a = anchor)
    (he : manyReceivingJet r B a (aeval (manyEntries Empty.elim B) p) (manyGridValueOver E p a) =
      pureCoordinates (2*r) (manyDirection I E)) :
    ∃ u : I × Fin 5 → E, (∀ i, fiveShears (fun j => u (i,j)) = B i) ∧
      ∀ (τ : K →+* E) (z : V → E), z ∘ lift = u →
      ∀ i : Fin (2*r) → Fin d,
        eval z (MvPolynomial.map τ (rename lift (manyDirectionNodeCompose h r p a K i))) =
          τ (pureCoordinates (2*r) (manyDirection I K ∘ h) i) :=
  manyDirectionNodeTrue h r p a lift B hb ((manyReceivingJet_pure_iff r p a B hb anchor ha hy).mp he)

#print axioms manyReceivingJet_pure_iff
#print axioms manyDirectionNodePure
end Q484.JointCrystal

