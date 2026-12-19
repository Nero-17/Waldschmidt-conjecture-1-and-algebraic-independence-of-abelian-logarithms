import Q484.Crystal.RealVeluFourGround23
import Q484.Crystal.RealVeluFixed23
import Q484.Crystal.RealVeluSpecNormalizeN7

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluSpecFour23 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (U : WeierstrassCurve k) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (count : TraceTorsionCount.{0} 3)
    {F L : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L] [DecidableEq L]
    (E : WeierstrassCurve.Affine F) [E.IsElliptic]
    (r : Point (E.baseChange L) →+ (spec z).toAffine.Point)
    (H : Fin 4 → AddSubgroup (Point (E.baseChange L)))
    [∀ j, Fintype (H j)] [∀ j, DecidableEq (H j)]
    (good : ∃ e : killedBy 4900 (Point (E.baseChange L)) ≃+ killedBy 4900 (spec z).toAffine.Point,
      ∀ x, (e x).val = r x.val)
    (ground : ∀ P : Point (E.baseChange L), (4900 : ℕ) • P = 0 →
      ∀ b, ∃ y : F, algebraMap F L y = affineCoords _ P b) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ)
    let src := (specialN7Identify (show spec z = spec z from rfl)).trans (specialN7Pick spec U hu ss z)
    (∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧ β j (src (r x)) = 0) →
    (∀ j, ∀ P ∈ H j, (4900 : ℕ) • P = 0) ∧
    (∀ j, ∃ f : H j ≃+ ((β j).comp src.toAddMonoidHom).ker,
      ∀ x, (f x).val = r x.val) ∧
    ∃ S : Fin 4 → F, ∀ j,
      (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords (E.baseChange L) x.val false) =
        algebraMap F L (S j) := by
  classical
  intro ζ J β src hH
  obtain ⟨cycl,twist,jj,_⟩ := specialN7Canonical U hu a ha
  obtain ⟨ww,anti⟩ := firstPeriodPointRelations ζ J cycl twist
  have order := firstPeriodLocalOrder J (firstPeriodPointW ζ) jj ww anti
    (count _ U 25 (by decide) (by decide)) (count _ U 196 (by decide) (by decide))
    (count _ U (25^2) (by decide) (by decide)) (count _ U (196^2) (by decide) (by decide))
  exact firstDeuringRealVeluFourGround23 E r src β H hH good order
    (firstDeuringRealVeluTorsionFixed23 E ground)

#print axioms firstDeuringRealVeluSpecFour23
end Q484.Crystal.NeroFirstCopy
