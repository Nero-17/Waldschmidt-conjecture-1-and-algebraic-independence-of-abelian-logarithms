import Q484.Crystal.RealVeluLiftFamily23
import Q484.Crystal.RealVeluTowerField23
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
open IsLocalRing
open scoped Classical
set_option maxHeartbeats 6000000
theorem firstDeuringRealVeluLiftTower23
    {K : Type} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] (B : ValuationSubring K)
    [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    [Algebra (ZMod 3) (ResidueField B)]
    (single : ∀ (k : IntermediateField (ZMod 3) (ResidueField B)), Finite k →
      ∀ (V : WeierstrassCurve k), V.IsElliptic →
      ∀ (T : Bool × Bool → MvPolynomial Bool k)
        (Y : WeierstrassCurve (ResidueField B)) [h : Y.IsElliptic]
        (a : AddMonoid.End Y.toAffine.Point),
        V.map (algebraMap k (ResidueField B)) = Y → a ≠ 0 →
        represents Y (MvPolynomial.map (algebraMap k (ResidueField B)) ∘ T) a →
        AtSomePlace (K := K) 3 V T)
    {I : Type} [Finite I]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (Y : I → WeierstrassCurve (ResidueField B)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End (Y i).toAffine.Point))
    (ss : ∀ i (P : (Y i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0) 
    [Infinite (ResidueField B)] [IsAlgClosed (ResidueField B)] [PerfectRing (ResidueField B) 3]
    (U : WeierstrassCurve (ResidueField B)) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : ResidueField B) (ha : a ^ 2 = -1)
    (count : TraceTorsionCount.{0} 3)
    (countE : TraceTorsionCount.{0} (ringChar K))
    (countD : TraceTorsionCount.{0} (ringChar (ResidueField B))) :
    ∃ F : IntermediateField ℚ K, ∃ dim : FiniteDimensional ℚ F, L ≤ F ∧
    letI := dim
    ∃ (V : I → WeierstrassCurve (integralPart B.toSubring F)) (hV : ∀ i, (V i).IsElliptic),
    letI := hV
    let W := fun i => (V i).map (integralPart B.toSubring F).subtype
    let spec := fun i => (W i).map (residue B)
    ∃ ss : (∀ i (P : (spec i).toAffine.Point), (3 : ℕ) • P = 0 → P = 0),
    (∀ i, ∃ f : (spec i).toAffine.Point ≃+ (Y i).toAffine.Point,
      linear_marking_over B F f ∧ linear_marking_over B F f.symm ∧
      ∃ (a : AddMonoid.End ((W i).map B.toSubring.subtype).toAffine.Point)
        (r : ((W i).map B.toSubring.subtype).toAffine.Point →+ (spec i).toAffine.Point),
      (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ Function.Surjective r ∧
      TracePointResidue (B := ↥B) B.toSubring.subtype (residue B)
        ((W i).map B.toSubring.subtype) (spec i) r ∧
      ∀ x, f (r (a x)) = β i (f (r x))) ∧
    ∃ D : IntermediateField F K, FiniteDimensional F D ∧
    FiniteDimensional ℚ (D.restrictScalars ℚ) ∧
    F ≤ D.restrictScalars ℚ ∧ L ≤ D.restrictScalars ℚ ∧
    (∀ z : K, (∃ x : D, algebraMap D K x = z) ↔
      ∃ y : D.restrictScalars ℚ, algebraMap (D.restrictScalars ℚ) K y = z) ∧
    ∃ (E : I → WeierstrassCurve.Affine D) (ell : ∀ z, (E z).IsElliptic),
    letI := ell
    ∀ z : I, (W z).map B.toSubring.subtype = (E z).baseChange K ∧
    (∀ P : Point ((E z).baseChange K), (4900 : ℕ) • P = 0 →
      ∀ b, ∃ y : D, algebraMap D K y = affineCoords _ P b) ∧
    ∃ r : Point ((E z).baseChange K) →+ (spec z).toAffine.Point,
      Function.Surjective r ∧
      TracePointResidue (B := ↥B) B.toSubring.subtype (IsLocalRing.residue B)
        ((E z).baseChange K) (spec z) r ∧
      (∃ e : killedBy 4900 (Point ((E z).baseChange K)) ≃+ killedBy 4900 (spec z).toAffine.Point,
        ∀ x, (e x).val = r x.val) ∧
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ)
    let src := (specialN7Identify (show spec z = spec z from rfl)).trans (specialN7Pick spec U hu ss z)
    ∃ (H : Fin 4 → AddSubgroup (Point ((E z).baseChange K))) (inst : ∀ j, Fintype (H j)),
      letI : ∀ j, Fintype (H j) := inst
      (∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧ β j (src (r x)) = 0) ∧
      (∀ j, Nat.card (H j) = firstDenominator j ^ 2) ∧
      (∀ j, ∃ f : H j ≃+ ((β j).comp src.toAddMonoidHom).ker,
        ∀ x, (f x).val = r x.val) ∧
      ∃ S : Fin 4 → D, ∀ j,
        (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords ((E z).baseChange K) x.val false) =
          algebraMap D K (S j) ∧
        ∃ s : ↥B, B.toSubring.subtype s = algebraMap D K (S j) ∧
          IsLocalRing.residue B s = (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords (spec z).toAffine (r x.val) false) ∧
          ∀ t : ↥B, B.toSubring.subtype t = algebraMap D K (S j) → t = s := by
  obtain ⟨F,dim,inc,V,hV,ssV,marked,D,fin,models⟩ :=
    firstDeuringRealVeluLiftFamily23 B single L Y β rat ns ss U hu a ha count countE countD
  obtain ⟨finite,contains,base,_,_,coords⟩ :=
    firstDeuringRealVeluTowerField23 inc D dim fin
  exact ⟨F,dim,inc,V,hV,ssV,marked,D,fin,finite,contains,base,coords,models⟩
#print axioms firstDeuringRealVeluLiftTower23
end Q484.Crystal.NeroFirstCopy