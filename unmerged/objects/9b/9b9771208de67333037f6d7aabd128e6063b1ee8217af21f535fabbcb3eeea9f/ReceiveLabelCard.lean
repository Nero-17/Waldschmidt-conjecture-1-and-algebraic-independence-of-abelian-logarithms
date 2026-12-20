import Q484.HeightFull.ReceiveFieldEmbedding
import Q484.HeightFull.VectorDiskLabelCard
namespace Q484.HeightDisk
open Q484.Crystal Q484.CrystalFull Q484.Height
open scoped Classical
variable {k F K : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F]
    [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point) (g : F →+* K)
    (cardD : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)

open scoped PeriodPair in
include e cardD in
theorem jetPointMap_card_size [Countable F] (pos : 0 < N) (j : F →+* ℂ)
    (size : Cardinal.mk K ≤ Cardinal.mk ℂ) (L : PeriodPair)
    (π : ℂ →+ (E.map j).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coord : ∀ z ∉ L.lattice,
      ℘[L] z = affineCoords (E.map j).toAffine (π z) false + (E.map j).b₂/12 ∧
      ℘'[L] z = 2*affineCoords (E.map j).toAffine (π z) true +
        (E.map j).a₁*affineCoords (E.map j).toAffine (π z) false + (E.map j).a₃)
    (surj : Function.Surjective π) :
    Nat.card {P : (E.map g).toAffine.Point // N • P = 0} = N^2 := by
  obtain ⟨i,ext⟩ := receiveEmbedding j g size
  exact jetPointMap_card_extend D E e g cardD pos j i ext L π ker coord surj
#print axioms jetPointMap_card_size
end Q484.HeightDisk
