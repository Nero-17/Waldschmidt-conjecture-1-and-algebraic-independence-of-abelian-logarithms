import Q484.HeightFull.RankArchTorusLongSlope
import Q484.HeightFull.LongDiskVector
open scoped Classical
namespace Q484.Height
open Q484.HeightFull Q484.HeightDisk Q484.Crystal PowerSeries
open Q484.HeightFull.MarkedArchSigmaData Q484.HeightGrid
attribute [local instance] MarkedArchSigmaData.group
set_option maxHeartbeats 1900000
variable {G A F V L : Type} [AddCommGroup G] [AddCommGroup A] [Field F] [AddCommGroup V]
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]
    {f : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {lg : A → ℂ}

theorem rankArchTorusVectorSum (d : MarkedArchSigmaData f g₂ x y S lg)
    (π : G →+ A) (β : G → F) (R a : G)
    (i : ℂ →+ V) (inj : Function.Injective i) (s : A → V) (h : G →+ V)
    (chart : ∀ g, π g ≠ 0 → h g = s (π g) + i (f (β g)))
    (chord : s (π a) + s (π R) = s (π (a+R)) -
      i (coverSlope d.X d.Y (lg (π a)) (lg (π R))))
    (ha : π a ≠ 0) (hr : π R ≠ 0) (hra : π (R+a) ≠ 0)
    (σ : F →+* L) (E : WeierstrassCurve L) [E.IsElliptic]
    (W Z : PowerSeries L) (z t : L)
    (P : A →+ E.toAffine.Point) (hi : Function.Injective P)
    (ez : P (π R) = longGroupPoint E W Z z)
    (hg₂ : σ g₂ = E.c₄/12)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords E.toAffine (P u) false + E.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords E.toAffine (P u) true +
      E.a₁*affineCoords E.toAffine (P u) false + E.a₃)
    (base : σ (β R) = t - longL E W Z z) :
    σ (β (R+a)) = σ (β a) + t - longL E W Z z -
      longDiskSlope E (P (π a)) (longGroupPoint E W Z z) := by
  rw [d.slopeValue _ _ _ _ (d.law _) (d.law _) ha hr,add_comm a R] at chord
  have eq : β (R+a) = β a + β R - algebraicSlope g₂ x y (π a) (π R) := by
    apply f.injective
    apply inj
    rw [map_sub f,map_add f,map_sub i,map_add i]
    apply add_left_cancel (a := s (π (R+a)))
    rw [← chart _ hra,map_add h,chart R hr,chart a ha]
    rw [show s (π (R+a)) = s (π a) + s (π R) +
        i (f (algebraicSlope g₂ x y (π a) (π R))) from (eq_sub_iff_add_eq.mp chord).symm]
    abel
  have ho : P (π a) ≠ -P (π R) := by
    rw [← map_neg]
    intro he
    apply hra
    rw [map_add,hi he,add_neg_cancel]
  rw [eq,map_sub,map_add,base,← ez,rankArchTorusLongSlope σ g₂ x y (π a) (π R) E _ _
    ((map_ne_zero_iff P hi).mpr ha) ((map_ne_zero_iff P hi).mpr hr) ho hg₂
    (hx _ ha) (hy _ ha) (hx _ hr) (hy _ hr)]
  ring
#print axioms rankArchTorusVectorSum
end Q484.Height
