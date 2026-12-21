import Q484.Crystal.ExceptionNeroFirstCMShiftTwoRawN7
import Q484.Crystal.TraceTransportBasisCech

namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true
variable {R B C T H : Type} [CommRing R]
    [CommRing B] [CommRing C] [CommRing T]
    [Algebra R B] [Algebra R C] [Algebra R T]
    [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
    [AddCommGroup H] [Module R H]

theorem firstCMShiftRepsN7 (X : TraceCechBasis R B C T) :
    let Y := kahlerChartSquare R B C T
    ∀ c : H ≃ₗ[R] Y.H1,
    let b := (X.equiv.trans (curveCechForms R B C T)).trans c.symm
    firstPDMk Y X.ω = c (b (1,0)) ∧ firstPDMk Y X.η = c (b (0,1)) := by
  intro Y c b
  have rep (p : R × R) : firstPDMk Y (X.vector p) = c (b p) := by
    let e := curveCechForms R B C T
    change firstPDMk Y (X.vector p) =
      c (c.symm (e (e.symm (firstPDMk Y (X.vector p)))))
    exact ((c.apply_symm_apply _).trans (e.apply_symm_apply _)).symm
  have h₀ : X.vector (1,0) = X.ω := by
    change (1:R) • X.ω + (0:R) • X.η = X.ω
    rw [one_smul,zero_smul,add_zero]
  have h₁ : X.vector (0,1) = X.η := by
    change (0:R) • X.ω + (1:R) • X.η = X.η
    rw [zero_smul,one_smul,zero_add]
  exact ⟨(congrArg (firstPDMk Y) h₀.symm).trans (rep (1,0)),
    (congrArg (firstPDMk Y) h₁.symm).trans (rep (0,1))⟩

theorem firstCMShiftTwoRepsN7 {L M J : Type}
    (F : PrimitiveCover R B C T B C T L M J) (i : L) (j : M)
    (X : TraceCechBasis R B C T) (U : Module.End R H) :
    let Y := kahlerChartSquare R B C T
    ∀ c : H ≃ₗ[R] Y.H1,
    let b := (X.equiv.trans (curveCechForms R B C T)).trans c.symm
    c (U (b (1,0))) = firstPDMk Y (F.cycles i j X.ω) →
    c (U (b (0,1))) = firstPDMk Y (F.cycles i j X.η) →
    ∀ z : LinearMap.ker Y.next,
      c (U (c.symm (firstPDMk Y z))) = firstPDMk Y (F.cycles i j z) := by
  intro Y c b e₀ e₁
  obtain ⟨h₀,h₁⟩ := firstCMShiftRepsN7 X c
  exact firstCMShiftTwoRawN7 F i j U c b X.ω X.η h₀ h₁ e₀ e₁

#print axioms firstCMShiftRepsN7
#print axioms firstCMShiftTwoRepsN7
end Q484.Crystal.NeroFirstCopy
