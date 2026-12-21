import Q484.Crystal.RealVeluGood23
import Q484.Crystal.RealVeluGroundCount23
import Q484.Crystal.RealVeluModelInput23
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
open IsLocalRing
open scoped Classical
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluModelGood23 (F : Type) {L : Type} [Field F] [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] [IsGalois F L] [CharZero F] [CharZero L] [DecidableEq L] [IsAlgClosed L] (B : ValuationSubring L)
    [DecidableEq (IsLocalRing.ResidueField B)] [CharP (IsLocalRing.ResidueField B) 3]
    [Infinite (IsLocalRing.ResidueField B)] [IsAlgClosed (IsLocalRing.ResidueField B)]
    [PerfectRing (IsLocalRing.ResidueField B) 3]
    (U : WeierstrassCurve (IsLocalRing.ResidueField B)) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : (IsLocalRing.ResidueField B)) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve (IsLocalRing.ResidueField B)) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    [Finite α] (count : TraceTorsionCount.{0} 3)
    (W : α → WeierstrassCurve B) [∀ i, (W i).IsElliptic]
    (hd : ∀ z, (W z).map (IsLocalRing.residue B) = spec z)
    (countE : TraceTorsionCount.{0} (ringChar L))
    (countD : TraceTorsionCount.{0} (ringChar (IsLocalRing.ResidueField B))) :
    ∃ D : IntermediateField F L, FiniteDimensional F D ∧
    ∃ (E : α → WeierstrassCurve.Affine D) (ell : ∀ z, (E z).IsElliptic),
    letI := ell
    ∀ z : α, (W z).map B.toSubring.subtype = (E z).baseChange L ∧
    (∀ P : Point ((E z).baseChange L), (4900 : ℕ) • P = 0 →
      ∀ b, ∃ y : D, algebraMap D L y = affineCoords _ P b) ∧
    ∃ r : Point ((E z).baseChange L) →+ (spec z).toAffine.Point,
      Function.Surjective r ∧
      TracePointResidue (B := ↥B) B.toSubring.subtype (IsLocalRing.residue B)
        ((E z).baseChange L) (spec z) r ∧
      (∃ e : killedBy 4900 (Point ((E z).baseChange L)) ≃+ killedBy 4900 (spec z).toAffine.Point,
        ∀ x, (e x).val = r x.val) ∧
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ)
    let src := (specialN7Identify (show spec z = spec z from rfl)).trans (specialN7Pick spec U hu ss z)
    ∃ (H : Fin 4 → AddSubgroup (Point ((E z).baseChange L))) (inst : ∀ j, Fintype (H j)),
      letI : ∀ j, Fintype (H j) := inst
      (∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧ β j (src (r x)) = 0) ∧
      (∀ j, Nat.card (H j) = firstDenominator j ^ 2) ∧
      (∀ j, ∃ f : H j ≃+ ((β j).comp src.toAddMonoidHom).ker,
        ∀ x, (f x).val = r x.val) ∧
      ∃ S : Fin 4 → D, ∀ j,
        (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords ((E z).baseChange L) x.val false) =
          algebraMap D L (S j) ∧
        ∃ s : ↥B, B.toSubring.subtype s = algebraMap D L (S j) ∧
          IsLocalRing.residue B s = (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords (spec z).toAffine (r x.val) false) ∧
          ∀ t : ↥B, B.toSubring.subtype t = algebraMap D L (S j) → t = s := by
  letI : CharP L (ringChar L) := ringChar.charP L
  letI : ∀ i, Finite {P : Point ((W i).map B.toSubring.subtype) // (4900 : ℕ) • P = 0} := by
    intro i
    letI : WeierstrassCurve.IsElliptic ((W i).map B.toSubring.subtype) := by
      change ((W i).map B.toSubring.subtype).IsElliptic
      infer_instance
    have card : Nat.card (killedBy 4900 (Point ((W i).map B.toSubring.subtype))) = 4900 ^ 2 := by
      apply countE L ((W i).map B.toSubring.subtype) 4900 (by decide)
      exact mt (CharP.cast_eq_zero_iff L (ringChar L) 4900).mpr
        (Nat.cast_ne_zero.mpr (by decide))
    exact Nat.finite_of_card_ne_zero (card.trans_ne (by decide))
  obtain ⟨D,dim,E,ell,he,ground⟩ := firstDeuringRealVeluModelInput23 F B W
  letI : IsGalois D L := by exact IsGalois.tower_top_of_isGalois F D L
  letI := dim
  letI := ell
  refine ⟨D,dim,E,ell,fun z => ?_⟩
  have hg := ground z
  rw [he z] at hg
  exact ⟨he z,hg,firstDeuringRealVeluGood23 B U hu a ha spec ss z count
    (E z) (W z) (he z) (hd z) countE countD hg⟩

#print axioms firstDeuringRealVeluModelGood23
end Q484.Crystal.NeroFirstCopy