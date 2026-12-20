import Q484.MixedSlots.FirstPeriodMarkedFamily
import Q484.MixedSlots.FirstPeriodKernelInput
import Q484.MixedSlots.FirstPeriodKernelLift
import Q484.Crystal.ExceptionNeroSpecialN7Canonical
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.MixedSlots Q484.Height IsLocalRing
set_option maxHeartbeats 2800000
theorem cupKernel23 {I K : Type} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)] [CharP (ResidueField B) 3]
    {R : Type} (src : I → R) (dst : I × Fin 4 → R)
    (W : R → WeierstrassCurve B) (E : R → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : R → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (he : ∀ i, (W i).map B.toSubring.subtype = E i) (hd : ∀ i, (W i).map (residue B) = D i)
    (countE : TraceTorsionCount.{0} (ringChar K)) (countD : TraceTorsionCount.{0} 3)
    {A G : R → Type}  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (G i)]
    (U : WeierstrassCurve (ResidueField B)) [U.IsElliptic] [IsAlgClosed (ResidueField B)] [Infinite (ResidueField B)] (hu : U = ⟨0,0,0,-1,0⟩) (a₀ : ResidueField B) (ha₀ : a₀^2 = -1) (a : ∀ i, A i ≃+ (E i).toAffine.Point) (b : ∀ i, (D i).toAffine.Point ≃+ U.toAffine.Point)
    (ι : ∀ i, A i →+ G i) (inj : ∀ i, Function.Injective (ι i))
    (u : ∀ l : I × Fin 4, A (src l.1) →+ A (dst l))
    (vc : ∀ l : I × Fin 4, G (src l.1) →+ G (dst l))
    (compat : ∀ l x, ι (dst l) (u l x) = vc l (ι (src l.1) x))
    (dual : ∀ l : I × Fin 4, G (dst l) →+ G (src l.1))
    (degree : ∀ l x, dual l (vc l x) = firstDenominator l.2 ^ 2 • x)

    (mark : ∀ r : ∀ i, (E i).toAffine.Point →+ (D i).toAffine.Point,
      (∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (r i)) →
      ∀ l x, b (dst l) (r (dst l) (a (dst l) (u l x))) =
        firstPeriodPointMaps (specialN7JEnd U hu a₀ ha₀).val (firstPeriodPointW (specialN7ZetaEnd U hu).val) l.2 (b (src l.1) (r (src l.1) (a (src l.1) x)))) :
    ∀ l, Nat.card (u l).ker = firstDenominator l.2 ^ 2 := by
  classical
  let J := (specialN7JEnd U hu a₀ ha₀).val
  let ζ := (specialN7ZetaEnd U hu).val
  obtain ⟨cycl,twist,jj,_,_⟩ := specialN7Canonical U hu a₀ ha₀
  obtain ⟨ww,anti⟩ := firstPeriodPointRelations ζ J cycl twist
  have order := firstPeriodLocalOrder J (firstPeriodPointW ζ) jj ww anti
    (countD _ U 25 (by decide) (by decide))
    (countD _ U 196 (by decide) (by decide))
    (countD _ U (25^2) (by decide) (by decide))
    (countD _ U (196^2) (by decide) (by decide))
  let β := firstPeriodPointMaps J (firstPeriodPointW ζ)
  obtain ⟨res,good,hL⟩ := firstPeriodMarkedFamily (I := I) (A := A) (G := G)
    B src dst W E D he hd countE countD a b ι inj u vc compat dual degree β mark
  choose torsion ht using good
  have pulled := firstPeriodKernelInput (E := fun i => A (src i)) (F := fun l => A (dst l))
    β res torsion ht (fun l => (u l).ker) hL u (fun _ => rfl)
  rintro ⟨i,j⟩
  exact firstPeriodKernelLift (F := fun z => A (dst (i,z))) (T := fun _ => U.toAffine.Point)
    (torsion i) (fun z => u (i,z)) β order (fun z => pulled (i,z)) j

#print axioms cupKernel23
end Q484.Crystal.NeroFirstCopy
