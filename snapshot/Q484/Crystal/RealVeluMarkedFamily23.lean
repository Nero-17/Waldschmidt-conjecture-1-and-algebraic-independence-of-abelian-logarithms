import Q484.Crystal.RealVeluMarkedSS23
import Q484.Crystal.RealVeluModelGood23
import Q484.Crystal.RealVeluGood23
import Q484.Crystal.RealVeluGroundCount23
import Q484.Crystal.RealVeluModelInput23
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
open IsLocalRing
open scoped Classical
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluMarkedFamily23 (F : Type) {L : Type} [Field F] [Field L] [Algebra F L]
    [Algebra.IsAlgebraic F L] [IsGalois F L] [CharZero F] [CharZero L] [DecidableEq L] [IsAlgClosed L] (B : ValuationSubring L)
    [DecidableEq (IsLocalRing.ResidueField B)] [CharP (IsLocalRing.ResidueField B) 3]
    [Infinite (IsLocalRing.ResidueField B)] [IsAlgClosed (IsLocalRing.ResidueField B)]
    [PerfectRing (IsLocalRing.ResidueField B) 3]
    (U : WeierstrassCurve (IsLocalRing.ResidueField B)) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : (IsLocalRing.ResidueField B)) (ha : a ^ 2 = -1)
    {α k : Type} [Field k] [Finite α]
    (V : α → WeierstrassCurve k) (T : α → Bool × Bool → MvPolynomial Bool k)
    (m : ∀ i, MarkedReduction B (V i) (T i))
    (ss₀ : ∀ i, letI := (m i).goodTarget
      ∀ P : (m i).target.toAffine.Point, (3 : ℕ) • P = 0 → P = 0)
    (count : TraceTorsionCount.{0} 3)
    (countE : TraceTorsionCount.{0} (ringChar L))
    (countD : TraceTorsionCount.{0} (ringChar (IsLocalRing.ResidueField B))) :
    let W := fun i => (m i).model
    letI ellW : ∀ i, (W i).IsElliptic := fun i => (m i).good
    let spec := fun i => (W i).map (IsLocalRing.residue B)
    let ss := fun i => firstDeuringRealVeluMarkedReductionSS23 (m i) (ss₀ i)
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
  dsimp
  let W := fun i => (m i).model
  letI : ∀ i, (W i).IsElliptic := fun i => (m i).good
  let spec := fun i => (W i).map (IsLocalRing.residue B)
  let ss := fun i => firstDeuringRealVeluMarkedReductionSS23 (m i) (ss₀ i)
  exact firstDeuringRealVeluModelGood23 F B U hu a ha spec ss count W
    (fun _ => rfl) countE countD

#print axioms firstDeuringRealVeluMarkedFamily23
end Q484.Crystal.NeroFirstCopy