import Q484.CrystalFull.TransportLiftSquareOpenLevel
import Q484.CrystalFull.TransportPowerKillDiamond
namespace Q484.Crystal
universe u
variable {O R k K : Type u} [CommRing O] [CommRing R] [CommRing k] [CommRing K]
  [Algebra O R] [Algebra O k] [Algebra k K] [Algebra R K]
set_option maxHeartbeats 2400000
def ReferenceOpen {T : Type u} [CommRing T] (A : WeierstrassCurve.Affine T)
    (b : pdInfinityRing A) (e d : A.CoordinateRing) (n : ℕ) :=
  IsCoprime (traceFrobZ A) b ∧ IsCoprime (traceFrobY A * e) d ∧
    traceTransportOverlapMap A b =
      algebraMap A.CoordinateRing (pdAffineIntersection A) e ^ 3 *
        traceTransportOverlapMap A (traceFrobZ A) ^ n
theorem ReferenceOpen.change {X Y : WeierstrassCurve.Affine K}
    {b : pdInfinityRing X} {e d : X.CoordinateRing} {n : ℕ}
    {B : pdInfinityRing Y} {E D : Y.CoordinateRing}
    (eq : X = Y) (hb : b ≍ B) (he : e ≍ E) (hd : d ≍ D)
    (h : ReferenceOpen X b e d n) : ReferenceOpen Y B E D n := by
  subst Y
  rw [← eq_of_heq hb,← eq_of_heq he,← eq_of_heq hd]
  exact h
theorem transport_reference_open_base (A : WeierstrassCurve.Affine O)
    (comm : ∀ z, algebraMap k K (algebraMap O k z) = algebraMap R K (algebraMap O R z))
    (sur : Function.Surjective (algebraMap R K))
    (nil : ∀ z, algebraMap R K z = 0 → IsNilpotent z)
    (b : pdInfinityRing A) (e d : A.CoordinateRing) (n : ℕ)
    (ov : ReferenceOpen (A.map (algebraMap O k)) ((traceCurveExtension A k).infinity b)
      ((traceCurveExtension A k).affine e) ((traceCurveExtension A k).affine d) n) :
    let W := A.map (algebraMap O R)
    let B := (traceCurveExtension A R).infinity b
    let C := (traceCurveExtension A R).affine e
    let D := (traceCurveExtension A R).affine d
    let f := traceCurveExtension W K
    let X := W.map (algebraMap R K)
    IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * C) D ∧
    IsLocalization.Away (traceFrobY W * C) (Localization.Away (traceTransportOverlapMap W B)) ∧
    IsLocalization.Away (traceFrobY X * f.affine C) (Localization.Away (traceTransportOverlapMap X (f.infinity B))) := by
  intro W B C D f X
  obtain ⟨eq,fa,fi⟩ := transport_reference_diamond A comm
  let E := A.map (algebraMap O k)
  obtain ⟨hb,hd,h,_⟩ := transport_open_scalar E (traceCurveExtension E K) _ _ _ n ov.1 ov.2.1 ov.2.2
  have out : ReferenceOpen X (f.infinity B) (f.affine C) (f.affine D) n :=
    ReferenceOpen.change eq (fi b) (fa e) (fa d) ⟨hb,hd,h⟩
  obtain ⟨u,v,l⟩ := transport_open_level W sur nil B C D n out
  exact ⟨u,v,l,transport_open_exact X _ _ n out.2.2⟩
#print axioms transport_reference_open_base
end Q484.Crystal
