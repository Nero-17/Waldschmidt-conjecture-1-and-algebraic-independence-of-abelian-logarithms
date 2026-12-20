import Q484.MixedSlots.FirstPeriodVeluKernelEquiv
import Q484.MixedSlots.FirstPeriodVeluChosenKernel
import Q484.Crystal.ExceptionNeroFirstVeluKerFiniteAt
import Q484.CrystalFull.Deuring72VeluPoints

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.CrystalFull Q484.Height WeierstrassCurve.Affine
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true

theorem firstDeuringRealVeluFiniteN7 {E D C T : Type}
    [AddCommGroup E] [AddCommGroup D] [AddCommGroup C] [AddCommGroup T]
    (j : Fin 4) (r : E →+ D) (src : D ≃+ C) (β : C →+ C)
    (φ : E →+ T)
    (ker : ∀ x, x ∈ φ.ker ↔ 4900 • x = 0 ∧ β (src (r x)) = 0)
    (good : ∃ e : killedBy 4900 E ≃+ killedBy 4900 D, ∀ x, (e x).val = r x.val)
    (order : Nat.card β.ker = firstDenominator j ^ 2) :
    Finite φ.ker ∧ Nat.card φ.ker = firstDenominator j ^ 2 := by
  obtain ⟨f,_⟩ := firstPeriodVeluKernelEquiv j r src β φ.ker ker good order
  let e : (β.comp src.toAddMonoidHom).ker ≃ β.ker :=
    { toFun := fun x => ⟨src x.val,x.property⟩
      invFun := fun x => ⟨src.symm x.val,by
        change β (src (src.symm x.val)) = 0
        rw [src.apply_symm_apply]
        exact x.property⟩
      left_inv := fun x => Subtype.ext (src.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (src.apply_symm_apply x.val) }
  have card := (Nat.card_congr (f.toEquiv.trans e)).trans order
  have nz : firstDenominator j ^ 2 ≠ 0 := by fin_cases j <;> decide
  exact ⟨Nat.finite_of_card_ne_zero (card.trans_ne nz),card⟩

theorem firstDeuringRealVeluPointsN7 {L : Type} [Field L] [DecidableEq L] [Infinite L] [IsAlgClosed L]
    {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas V) (B : TraceAtlas W) (φ : V.Point →+ W.Point)
    {D C : Type} [AddCommGroup D] [AddCommGroup C]
    (j : Fin 4) (r : V.Point →+ D) (src : D ≃+ C) (β : C →+ C)
    (ker : ∀ x, x ∈ φ.ker ↔ 4900 • x = 0 ∧ β (src (r x)) = 0)
    (good : ∃ e : killedBy 4900 V.Point ≃+ killedBy 4900 D, ∀ x, (e x).val = r x.val)
    (order : Nat.card β.ker = firstDenominator j ^ 2)
    (pull : W.FunctionField →ₐ[L] V.FunctionField) (ev : tracePullEval A φ pull)
    (degree : letI := pull.toRingHom.toAlgebra;
      Module.finrank W.FunctionField V.FunctionField = firstDenominator j ^ 2) :
    ∃ _ : Finite φ.ker, ∃ _ : Fintype φ.ker, ∃ inst : Fintype (Multiplicative φ.ker),
    letI := inst
    Nat.card φ.ker = firstDenominator j ^ 2 ∧
    ∃ a b c d e : L, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      ∀ P : V.Point, φ P ≠ 0 →
      (∑ i : Multiplicative φ.ker, affineCoords V (P + (i.toAdd : V.Point)) false) =
        a * affineCoords W (φ P) false + b ∧
      (∑ i : Multiplicative φ.ker, affineCoords V (P + (i.toAdd : V.Point)) true) =
        c * affineCoords W (φ P) true + d * affineCoords W (φ P) false + e := by
  classical
  obtain ⟨fin,card⟩ := firstDeuringRealVeluFiniteN7 j r src β φ ker good order
  letI : Finite φ.ker := fin
  letI : Fintype φ.ker := Fintype.ofFinite _
  letI : Fintype (Multiplicative φ.ker) := Fintype.ofFinite _
  refine ⟨fin,inferInstance,inferInstance,card,?_⟩
  exact deuring72_velu_points A B φ pull ev (degree.trans card.symm)
#print axioms firstDeuringRealVeluFiniteN7
#print axioms firstDeuringRealVeluPointsN7
end Q484.Crystal.NeroFirstCopy
