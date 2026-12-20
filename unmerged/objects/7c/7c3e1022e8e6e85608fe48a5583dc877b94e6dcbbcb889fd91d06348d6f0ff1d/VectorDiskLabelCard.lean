import Q484.HeightFull.LongDivisionLabel
import Q484.CrystalFull.JetModelPeriodBound
namespace Q484.HeightDisk
open Q484.Crystal Q484.CrystalFull Q484.Height
open scoped Classical
variable {k F K : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F]
    [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point) (g : F →+* K)
    (cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)

include e cardD in
theorem jetPointMap_card
    (bound : Finite (killedBy N (E.map g).toAffine.Point) ∧
      Nat.card (killedBy N (E.map g).toAffine.Point) ≤ N^2) :
    Nat.card {P : (E.map g).toAffine.Point // N • P = 0} = N^2 := by
  letI := bound.1
  have inj : Function.Injective (torsionProjection N (jetPointMap E g)) :=
    fun _ _ h => Subtype.ext (jetPointMap_inj E g (congrArg Subtype.val h))
  have size : Nat.card (killedBy N E.toAffine.Point) = N^2 :=
    (Nat.card_congr e.toEquiv).trans cardD
  have lower := Nat.card_le_card_of_injective _ inj
  exact le_antisymm bound.2 (size.ge.trans lower)

include e cardD in
theorem jetPointMap_card_period (pos : 0 < N) (periods : JetModelLayerPeriods (E.map g)) :
    Nat.card {P : (E.map g).toAffine.Point // N • P = 0} = N^2 :=
  jetPointMap_card D E e g cardD (jetModelPeriodBound (E.map g) periods pos)

#print axioms jetPointMap_card
#print axioms jetPointMap_card_period

open scoped PeriodPair in
include e cardD in
theorem jetPointMap_card_extend (pos : 0 < N) (j : F →+* ℂ) (i : K →+* ℂ)
    (ext : i.comp g = j) (L : PeriodPair)
    (π : ℂ →+ (E.map j).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coord : ∀ z ∉ L.lattice,
      ℘[L] z = affineCoords (E.map j).toAffine (π z) false + (E.map j).b₂/12 ∧
      ℘'[L] z = 2*affineCoords (E.map j).toAffine (π z) true +
        (E.map j).a₁*affineCoords (E.map j).toAffine (π z) false + (E.map j).a₃)
    (surj : Function.Surjective π) :
    Nat.card {P : (E.map g).toAffine.Point // N • P = 0} = N^2 := by
  apply jetPointMap_card_period D E e g cardD pos
  refine ⟨i,L,?_⟩
  have eq : (E.map g).map i = E.map j := by rw [← ext]; rfl
  rw [eq]
  exact ⟨π,ker,coord,surj⟩
#print axioms jetPointMap_card_extend
end Q484.HeightDisk
