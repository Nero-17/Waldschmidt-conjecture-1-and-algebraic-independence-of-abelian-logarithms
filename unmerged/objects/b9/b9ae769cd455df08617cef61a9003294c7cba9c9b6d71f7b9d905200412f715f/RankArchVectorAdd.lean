import Q484.HeightFull.RankArchTorusVectorChord
import Q484.HeightFull.RankArchTorusLongSlope
namespace Q484.Height
open Q484.HeightFull Q484.HeightFull.MarkedArchSigmaData Q484.HeightDisk Q484.Crystal
open scoped Classical
attribute [local instance] MarkedArchSigmaData.group
variable {G A F V L : Type} [AddCommGroup G] [AddCommGroup A] [Field F] [AddCommGroup V]
    [Field L] [CharZero L] [DecidableEq L]
    {f : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {lg : A → ℂ}
set_option maxHeartbeats 1800000

theorem rankArchVectorAdd (d : MarkedArchSigmaData f g₂ x y S lg)
    (π : G →+ A) (β : G → F)
    (expV : ℂ × ℂ →+ V) (i : ℂ →+ V) (inj : Function.Injective i)
    (sec : d.C → V) (h : G →+ V)
    (chart : ∀ z b, d.proj z ≠ 0 → expV (z,b + d.ζ z) = sec (d.proj z) + i b)
    (read : ∀ a, π a ≠ 0 → h a = sec (d.emb (π a)) + i (f (β a)))
    (σ : F →+* L) (E : WeierstrassCurve L) [E.IsElliptic]
    (P : A →+ E.toAffine.Point)
    (hg₂ : σ g₂ = E.c₄/12)
    (hx : ∀ u, u ≠ 0 → σ (x u) = affineCoords E.toAffine (P u) false + E.b₂/12)
    (hy : ∀ u, u ≠ 0 → σ (y u) = 2*affineCoords E.toAffine (P u) true +
      E.a₁*affineCoords E.toAffine (P u) false + E.a₃) :
    ∀ a c, P (π a) ≠ 0 → P (π c) ≠ 0 → P (π a) + P (π c) ≠ 0 →
      σ (β (a+c)) = σ (β a) + σ (β c) -
        (longAffineSlope E (P (π a)) (P (π c)) + E.a₁/2) := by
  intro a c na nc ns
  have ha : π a ≠ 0 := fun e => na (by rw [e,map_zero])
  have hc : π c ≠ 0 := fun e => nc (by rw [e,map_zero])
  have hs : π (a+c) ≠ 0 := fun e => ns (by rw [← map_add P,← map_add π,e,map_zero])
  have chord := rankArchTorusVectorChord d π c a expV i sec chart ha hc (by rwa [add_comm])
  rw [d.slopeValue _ _ _ _ (d.law _) (d.law _) ha hc] at chord
  have eq : β (a+c) = β a + β c - algebraicSlope g₂ x y (π a) (π c) := by
    apply f.injective
    apply inj
    rw [map_sub f,map_add f,map_sub i,map_add i]
    apply add_left_cancel (a := sec (d.emb (π (a+c))))
    rw [← read _ hs,map_add h,read a ha,read c hc,
      ← eq_sub_iff_add_eq.mp chord]
    abel
  have hv := rankArchTorusLongSlope σ g₂ x y (π a) (π c) E _ _ na nc
    (fun e => ns (by rw [e,neg_add_cancel])) hg₂ (hx _ ha) (hy _ ha) (hx _ hc) (hy _ hc)
  rw [eq,map_sub,map_add,← hv,longDiskSlope,if_neg (by simp [na,nc,ns])]
#print axioms rankArchVectorAdd
end Q484.Height
