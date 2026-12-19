import Q484.Crystal.RealVeluDefineFour23
import Q484.Crystal.RealVeluCorrection23
import Q484.Crystal.RealVeluSpecNormalizeN7

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluFourCorrection23 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (U : WeierstrassCurve k) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (count : TraceTorsionCount.{0} 3)
    {F L O : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L] [DecidableEq L]
    [CommRing O] (ι : O →+* L) (inj : Function.Injective ι) (red : O →+* k)
    (E : WeierstrassCurve.Affine F) [E.IsElliptic]
    (r : Point (E.baseChange L) →+ (spec z).toAffine.Point)
    (good : ∃ e : killedBy 4900 (Point (E.baseChange L)) ≃+ killedBy 4900 (spec z).toAffine.Point,
      ∀ x, (e x).val = r x.val)
    (ground : ∀ P : Point (E.baseChange L), (4900 : ℕ) • P = 0 →
      ∀ b, ∃ y : F, algebraMap F L y = affineCoords _ P b)
    (integral : ∀ P : Point (E.baseChange L), (4900 : ℕ) • P = 0 → P ≠ 0 →
      ∃ x : O, ι x = affineCoords _ P false ∧ red x = affineCoords (spec z).toAffine (r P) false) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ)
    let src := (specialN7Identify (show spec z = spec z from rfl)).trans (specialN7Pick spec U hu ss z)
    ∃ (H : Fin 4 → AddSubgroup (Point (E.baseChange L))) (inst : ∀ j, Fintype (H j)),
      letI : ∀ j, Fintype (H j) := inst
      (∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧ β j (src (r x)) = 0) ∧
      (∀ j, Nat.card (H j) = firstDenominator j ^ 2) ∧
      (∀ j, ∃ f : H j ≃+ ((β j).comp src.toAddMonoidHom).ker,
        ∀ x, (f x).val = r x.val) ∧
      ∃ S : Fin 4 → F, ∀ j,
        (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords (E.baseChange L) x.val false) =
          algebraMap F L (S j) ∧
        ∃ s : O, ι s = algebraMap F L (S j) ∧
          red s = (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords (spec z).toAffine (r x.val) false) ∧
          ∀ t : O, ι t = algebraMap F L (S j) → t = s := by
  intro ζ J β src
  obtain ⟨cycl,twist,jj,_⟩ := specialN7Canonical U hu a ha
  obtain ⟨ww,anti⟩ := firstPeriodPointRelations ζ J cycl twist
  have order := firstPeriodLocalOrder J (firstPeriodPointW ζ) jj ww anti
    (count _ U 25 (by decide) (by decide)) (count _ U 196 (by decide) (by decide))
    (count _ U (25^2) (by decide) (by decide)) (count _ U (196^2) (by decide) (by decide))
  obtain ⟨H,hH,fin,card,equiv⟩ := firstDeuringRealVeluDefineFour23 r src β good order
  letI inst : ∀ j, Fintype (H j) := fun j => @Fintype.ofFinite _ (fin j)
  refine ⟨H,inst,hH,card,equiv,?_⟩
  exact firstDeuringRealVeluCorrection23 ι inj red (spec z) E r H
    (fun j P h => ((hH j P).mp h).1) ground integral

#print axioms firstDeuringRealVeluFourCorrection23
end Q484.Crystal.NeroFirstCopy
