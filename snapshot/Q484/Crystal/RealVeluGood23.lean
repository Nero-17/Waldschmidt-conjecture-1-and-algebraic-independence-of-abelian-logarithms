import Q484.Crystal.RealVeluActualFour23
import Q484.CrystalFull.JetLabelCount
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
open IsLocalRing
open scoped Classical
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluGood23 {F L : Type} [Field F] [Field L] [Algebra F L]
    [IsGalois F L] [DecidableEq L] [IsAlgClosed L] (B : ValuationSubring L)
    [DecidableEq (IsLocalRing.ResidueField B)] [CharP (IsLocalRing.ResidueField B) 3]
    [Infinite (IsLocalRing.ResidueField B)] [IsAlgClosed (IsLocalRing.ResidueField B)]
    [PerfectRing (IsLocalRing.ResidueField B) 3]
    (U : WeierstrassCurve (IsLocalRing.ResidueField B)) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : (IsLocalRing.ResidueField B)) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve (IsLocalRing.ResidueField B)) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (count : TraceTorsionCount.{0} 3)
    (E : WeierstrassCurve.Affine F) [E.IsElliptic]
    (W : WeierstrassCurve B)
    (he : W.map B.toSubring.subtype = E.baseChange L)
    (hd : W.map (IsLocalRing.residue B) = spec z)
    (countE : TraceTorsionCount.{0} (ringChar L))
    (countD : TraceTorsionCount.{0} (ringChar (IsLocalRing.ResidueField B)))
    (ground : ∀ P : Point (E.baseChange L), (4900 : ℕ) • P = 0 →
      ∀ b, ∃ y : F, algebraMap F L y = affineCoords _ P b) :
    ∃ r : Point (E.baseChange L) →+ (spec z).toAffine.Point,
      Function.Surjective r ∧
      TracePointResidue (B := ↥B) B.toSubring.subtype (IsLocalRing.residue B)
        (E.baseChange L) (spec z) r ∧
      (∃ e : killedBy 4900 (Point (E.baseChange L)) ≃+ killedBy 4900 (spec z).toAffine.Point,
        ∀ x, (e x).val = r x.val) ∧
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
        ∃ s : ↥B, B.toSubring.subtype s = algebraMap F L (S j) ∧
          IsLocalRing.residue B s = (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords (spec z).toAffine (r x.val) false) ∧
          ∀ t : ↥B, B.toSubring.subtype t = algebraMap F L (S j) → t = s := by
  letI : WeierstrassCurve.IsElliptic (E.baseChange L) := by
    change (E.map (algebraMap F L)).IsElliptic
    exact ⟨by rw [WeierstrassCurve.map_Δ]; exact E.isUnit_Δ.map _⟩
  have unit : IsUnit ((4900 : ℕ) : B) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast, Ne, CharP.cast_eq_zero_iff (IsLocalRing.ResidueField B) 3 4900]
    decide
  obtain ⟨r, sur, hr, good⟩ := jetLabelCount B W (E.baseChange L) (spec z) he hd
    (N := 4900) unit countE countD
  refine ⟨r, sur, hr, good, ?_⟩
  exact firstDeuringRealVeluActualFour23 U hu a ha spec ss z count
    (O := ↥B) B.toSubring.subtype (fun _ _ h => Subtype.ext h)
    (IsLocalRing.residue B) E r good ground hr

#print axioms firstDeuringRealVeluGood23
end Q484.Crystal.NeroFirstCopy