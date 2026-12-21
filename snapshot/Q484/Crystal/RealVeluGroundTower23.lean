import Q484.Crystal.RealVeluGroundField23
import Q484.Crystal.RealVeluFixed23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height WeierstrassCurve.Affine

theorem firstDeuringRealVeluTowerEq23 {F L : Type} [Field F] [Field L]
    [Algebra F L] (D : IntermediateField F L) (E : WeierstrassCurve.Affine F) :
    (E.baseChange D).baseChange L = E.baseChange L := by
  rfl

theorem firstDeuringRealVeluGroundTower23 (F : Type) [Field F]
    {L I : Type} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [Finite I]
    [DecidableEq L] (E : I → WeierstrassCurve.Affine F) [∀ i, (E i).IsElliptic]
    [∀ i, Finite {P : Point ((E i).baseChange L) // (4900 : ℕ) • P = 0}] :
    ∃ D : IntermediateField F L, FiniteDimensional F D ∧
      (∀ i, ((E i).baseChange D).baseChange L = (E i).baseChange L) ∧
      ∀ i (P : Point (((E i).baseChange D).baseChange L)), (4900 : ℕ) • P = 0 →
        ∀ b, ∃ a : D, algebraMap D L a = affineCoords _ P b := by
  obtain ⟨D, dim, ground⟩ := firstDeuringRealVeluGroundField23 F
    (fun i => Point ((E i).baseChange L))
    (fun i P b => affineCoords ((E i).baseChange L) P b)
  refine ⟨D, dim, fun i => firstDeuringRealVeluTowerEq23 D (E i), ?_⟩
  exact ground

#print axioms firstDeuringRealVeluTowerEq23
#print axioms firstDeuringRealVeluGroundTower23
end Q484.Crystal.NeroFirstCopy
