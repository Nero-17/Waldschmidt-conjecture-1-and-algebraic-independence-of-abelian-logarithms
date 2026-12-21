import Q484.Crystal.RealVeluSumReduce23
import Q484.Crystal.RealVeluTorsionSum23
import Q484.Crystal.RealVeluFixed23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve.Affine
attribute [local instance] weierstrassAction

theorem firstDeuringRealVeluCorrection23
    {F L O k : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L] [DecidableEq L]
    [CommRing O] [Field k] [DecidableEq k]
    (ι : O →+* L) (inj : Function.Injective ι) (red : O →+* k)
    (D : WeierstrassCurve k) [D.IsElliptic]
    (E : WeierstrassCurve.Affine F) [E.IsElliptic]
    (r : Point (E.baseChange L) →+ D.toAffine.Point)
    (H : Fin 4 → AddSubgroup (Point (E.baseChange L)))
    [∀ j, Fintype (H j)] [∀ j, DecidableEq (H j)]
    (torsion : ∀ j, ∀ P ∈ H j, (4900 : ℕ) • P = 0)
    (ground : ∀ P : Point (E.baseChange L), (4900 : ℕ) • P = 0 →
      ∀ b, ∃ y : F, algebraMap F L y = affineCoords _ P b)
    (integral : ∀ P : Point (E.baseChange L), (4900 : ℕ) • P = 0 → P ≠ 0 →
      ∃ x : O, ι x = affineCoords _ P false ∧ red x = affineCoords D.toAffine (r P) false) :
    ∃ S : Fin 4 → F, ∀ j,
      (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords (E.baseChange L) x.val false) =
        algebraMap F L (S j) ∧
      ∃ s : O, ι s = algebraMap F L (S j) ∧
        red s = (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords D.toAffine (r x.val) false) ∧
        ∀ t : O, ι t = algebraMap F L (S j) → t = s := by
  obtain ⟨S,hS⟩ := firstDeuringRealVeluTorsionSum23 E H torsion
    (firstDeuringRealVeluTorsionFixed23 E ground)
  refine ⟨S, fun j => ⟨hS j, ?_⟩⟩
  apply firstDeuringRealVeluSumReduce23 ι inj red D r (H j)
    (fun x => affineCoords (E.baseChange L) x.val false) (S j) (hS j)
  intro x hx
  exact integral x.val (torsion j x.val x.property) (fun h => hx (Subtype.ext h))

#print axioms firstDeuringRealVeluCorrection23
end Q484.Crystal.NeroFirstCopy
