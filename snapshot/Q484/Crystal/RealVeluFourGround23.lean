import Q484.Crystal.RealVeluFiniteN7
import Q484.Crystal.RealVeluTorsionSum23

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.CrystalFull Q484.Height Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 2500000

theorem firstDeuringRealVeluFourGround23 {F L : Type} [Field F] [Field L] [Algebra F L]
    [IsGalois F L] [DecidableEq L]
    (E : WeierstrassCurve.Affine F) [E.IsElliptic]
    {D C : Type} [AddCommGroup D] [AddCommGroup C]
    (r : Point (E.baseChange L) →+ D) (src : D ≃+ C) (β : Fin 4 → C →+ C)
    (H : Fin 4 → AddSubgroup (Point (E.baseChange L)))
    [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]
    (hH : ∀ a x, x ∈ H a ↔ (4900 : ℕ) • x = 0 ∧ β a (src (r x)) = 0)
    (good : ∃ e : killedBy 4900 (Point (E.baseChange L)) ≃+ killedBy 4900 D,
      ∀ x, (e x).val = r x.val)
    (order : ∀ a, Nat.card (β a).ker = firstDenominator a ^ 2)
    (fixed : ∀ (g : L ≃ₐ[F] L) (P : Point (E.baseChange L)),
      (4900 : ℕ) • P = 0 → g • P = P) :
    (∀ a, ∀ P ∈ H a, (4900 : ℕ) • P = 0) ∧
    (∀ a, ∃ f : H a ≃+ ((β a).comp src.toAddMonoidHom).ker,
      ∀ x, (f x).val = r x.val) ∧
    ∃ S : Fin 4 → F, ∀ a,
      (∑ x ∈ Finset.univ.erase (0 : H a), affineCoords (E.baseChange L) x.val false) =
        algebraMap F L (S a) := by
  have torsion : ∀ a, ∀ P ∈ H a, (4900 : ℕ) • P = 0 :=
    fun a P h => ((hH a P).mp h).1
  refine ⟨torsion, ?_, firstDeuringRealVeluTorsionSum23 E H torsion fixed⟩
  intro a
  exact firstPeriodVeluKernelEquiv a r src (β a) (H a) (hH a) good (order a)

#print axioms firstDeuringRealVeluFourGround23
end Q484.Crystal.NeroFirstCopy
