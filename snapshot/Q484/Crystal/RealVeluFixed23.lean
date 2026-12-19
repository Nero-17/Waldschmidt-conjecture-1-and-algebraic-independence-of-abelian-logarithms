import Q484.MixedSlots.FirstVeluKernelGround

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction

variable {F L : Type} [Field F] [Field L] [Algebra F L] [DecidableEq L]

theorem firstDeuringRealVeluFixed23
    (E : WeierstrassCurve.Affine F) [E.IsElliptic]
    (P : Point (E.baseChange L))
    (ground : ∀ b, ∃ a : F, algebraMap F L a = affineCoords _ P b)
    (g : L ≃ₐ[F] L) : g • P = P := by
  have eq (b : Bool) : affineCoords _ (g • P) b = affineCoords _ P b := by
    have act : g (affineCoords _ P b) = affineCoords _ (g • P) b := by
      cases P with
      | zero => exact map_zero g
      | some x y h => cases b <;> rfl
    obtain ⟨a, ha⟩ := ground b
    rw [← act, ← ha]
    exact g.commutes a
  by_cases h : P = 0
  · rw [h, smul_zero]
  have hn : g • P ≠ 0 := by
    intro he
    apply h
    simpa only [inv_smul_smul, smul_zero] using congrArg (fun y => g⁻¹ • y) he
  generalize g • P = Q at hn eq ⊢
  cases Q with
  | zero => exact (hn rfl).elim
  | some a b h₁ =>
    cases P with
    | zero => exact (h rfl).elim
    | some c d h₂ =>
      have hx : a = c := eq false
      have hy : b = d := eq true
      subst c
      subst d
      rfl

theorem firstDeuringRealVeluTorsionFixed23
    (E : WeierstrassCurve.Affine F) [E.IsElliptic]
    (ground : ∀ P : Point (E.baseChange L), 4900 • P = 0 →
      ∀ b, ∃ a : F, algebraMap F L a = affineCoords _ P b)
    (g : L ≃ₐ[F] L) (P : Point (E.baseChange L)) (h : 4900 • P = 0) :
    g • P = P :=
  firstDeuringRealVeluFixed23 E P (ground P h) g

#print axioms firstDeuringRealVeluFixed23
#print axioms firstDeuringRealVeluTorsionFixed23
end Q484.Crystal.NeroFirstCopy
