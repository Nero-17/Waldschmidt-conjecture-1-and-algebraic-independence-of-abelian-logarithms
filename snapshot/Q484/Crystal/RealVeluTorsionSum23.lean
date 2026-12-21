import Q484.Crystal.RealVeluGroundSumN7

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction

theorem firstDeuringRealVeluTorsionSum23 {F L : Type} [Field F] [Field L] [Algebra F L]
    [IsGalois F L] [DecidableEq L]
    (E : WeierstrassCurve.Affine F) [E.IsElliptic]
    (H : Fin 4 → AddSubgroup (Point (E.baseChange L)))
    [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]
    (torsion : ∀ a, ∀ P ∈ H a, (4900 : ℕ) • P = 0)
    (fixed : ∀ (g : L ≃ₐ[F] L) (P : Point (E.baseChange L)),
      (4900 : ℕ) • P = 0 → g • P = P) :
    ∃ S : Fin 4 → F, ∀ a,
      (∑ x ∈ Finset.univ.erase (0 : H a), affineCoords (E.baseChange L) x.val false) =
        algebraMap F L (S a) := by
  refine Classical.axiomOfChoice (β := fun _ : Fin 4 => F)
    (r := fun a s => (∑ x ∈ Finset.univ.erase (0 : H a),
      affineCoords (E.baseChange L) x.val false) = algebraMap F L s) ?_
  intro a
  have stable (g : L ≃ₐ[F] L) (P : H a) : g • P.val ∈ H a := by
    rw [fixed g P.val (torsion a P.val P.property)]
    exact P.property
  obtain ⟨s, hs⟩ := firstVeluSumGround E (H a) stable
  exact ⟨s, hs.symm⟩

#print axioms firstDeuringRealVeluTorsionSum23
end Q484.Crystal.NeroFirstCopy
