import Q484.CrystalFull.TransportAvoidKernelAction
import Q484.CrystalFull.TransportAvoidKernelExtend
namespace Q484.Crystal
open Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 4200000
theorem transport_vertical_compare (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p)
    {B L R J H : Type u} [CommRing B] [CommRing L] [CommRing R] [CommRing J] [CommRing H]
    [Algebra B L] [Algebra B R] [Algebra B H] (ρ : B →+* k)
(D : WeierstrassCurve.Affine B)
    [Algebra D.CoordinateRing J] [Algebra (pdInfinityRing D) J] [Algebra R J]
    [Algebra (pdAffineIntersection D) J] [Algebra (pdInfinityRing D) R]
    [IsScalarTower D.CoordinateRing (pdAffineIntersection D) J]
    [IsScalarTower (pdInfinityRing D) (pdAffineIntersection D) J] [IsScalarTower (pdInfinityRing D) R J]
    [Algebra R H] [Algebra D.CoordinateRing H] [Algebra L H] [Algebra J H] [Algebra D.CoordinateRing L]
    [IsScalarTower R J H] [IsScalarTower D.CoordinateRing J H] [IsScalarTower D.CoordinateRing L H]
    (c : D.CoordinateRing) (b : pdInfinityRing D)
    [IsLocalization.Away (algebraMap D.CoordinateRing L c) H] [IsLocalization.Away b R]
    [Algebra B J] [IsScalarTower B D.CoordinateRing J] [IsScalarTower B (pdInfinityRing D) J]
    (d : D.CoordinateRing) [IsLocalization.Away d L]
    (l : D.CoordinateRing →ₐ[B] L) (r : pdInfinityRing D →ₐ[B] R)
    (h : pdAffineIntersection D →ₐ[B] H)
    (hl : ∀ x, h (algebraMap D.CoordinateRing (pdAffineIntersection D) x) = algebraMap L H (l x))
    (hr : ∀ x, h (traceTransportOverlapMap D x) = algebraMap R H (r x))
    (F : L →+* E.toAffine.FunctionField) (G : R →+* E.toAffine.FunctionField)
    (nc : F (algebraMap D.CoordinateRing L c) ≠ 0)
    (hc : ∀ x, F (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing x)) =
      algebraMap k E.toAffine.FunctionField (ρ x))
    (gc : ∀ x, G (algebraMap (pdInfinityRing D) R (algebraMap B (pdInfinityRing D) x)) =
      algebraMap k E.toAffine.FunctionField (ρ x))
    (V : WeierstrassCurve.Affine k) (f : pdAffineIntersection V →ₐ[k] E.toAffine.FunctionField)
    (q : k)
    (fx : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V)) = traceGenericX E.toAffine)
    (fy : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V)) =
      traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField q)
    (gs : ∀ i, F (algebraMap D.CoordinateRing L (![traceFrobX D,traceFrobY D] i)) =
      f (algebraMap V.CoordinateRing (pdAffineIntersection V) (![traceFrobX V,traceFrobY V] i)))
    (ms : ∀ i, G (algebraMap (pdInfinityRing D) R (![traceFrobT D,traceFrobZ D] i)) =
      f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (![traceFrobT V,traceFrobZ V] i)))
    (act : ∀ᶠ P in cofinite, ∀ h : L →+* k,
      (∀ a, h (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing a)) = ρ a) →
      h (pdLocX D L) = affineCoords E.toAffine P false →
      h (pdLocY D L) = affineCoords E.toAffine P true - q →
      h (l (traceFrobX D)) = affineCoords E.toAffine (β P) false ∧ h (l (traceFrobY D)) = affineCoords E.toAffine (β P) true - q) :
    (∀ i, F (l (![traceFrobX D,traceFrobY D] i)) =
      p (f (algebraMap V.CoordinateRing (pdAffineIntersection V) (![traceFrobX V,traceFrobY V] i)))) ∧
    ∀ i, G (r (![traceFrobT D,traceFrobZ D] i)) =
      p (f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (![traceFrobT V,traceFrobZ V] i))) := by
  have sx : F (pdLocX D L) = f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V)) := gs 0
  have sy : F (pdLocY D L) = f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V)) := gs 1
  have st : G (algebraMap (pdInfinityRing D) R (traceFrobT D)) =
      f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobT V)) := ms 0
  have sz : G (algebraMap (pdInfinityRing D) R (traceFrobZ D)) =
      f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobZ V)) := ms 1
  have az : algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V) *
      algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobZ V) = 1 :=
    (pdOverlapIso_coordinates V).2.2.2
  have at' : algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobT V) =
      algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V) *
      algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobZ V) :=
    (pdOverlapIso_coordinates V).2.2.1
  obtain ⟨j,jl,jr⟩ := transport_vertical_extend (J:=J) (H:=H) D c b F G nc
    (fun x => (hc x).trans (gc x).symm) (by rw [st,sx,sz,at',map_mul]) (by rw [sy,sz,← map_mul,az,map_one])
  obtain ⟨ex,ey⟩ := transport_vertical_action E A β p hp ρ D d F hc q (sx.trans fx) (sy.trans fy) _ _ act
  rw [← fx] at ex
  rw [← fy] at ey
  have hz := congrArg j (congrArg h (pdOverlapIso_coordinates D).2.2.2)
  have ht := congrArg j (congrArg h (pdOverlapIso_coordinates D).2.2.1)
  change j (h (algebraMap D.CoordinateRing (pdAffineIntersection D) (traceFrobY D) *
    traceTransportOverlapMap D (traceFrobZ D))) = j (h 1) at hz
  change j (h (traceTransportOverlapMap D (traceFrobT D))) =
    j (h (algebraMap D.CoordinateRing (pdAffineIntersection D) (traceFrobX D) *
    traceTransportOverlapMap D (traceFrobZ D))) at ht
  rw [map_mul,hl,hr,map_mul,jl,jr,ey,map_one,map_one] at hz
  rw [map_mul,hl,hr,hr,map_mul,jl,jr,jr,ex] at ht
  have bz := congrArg p (congrArg f az)
  rw [map_mul,map_mul,map_one,map_one] at bz
  have eq := (eq_inv_of_mul_eq_one_right hz).trans (eq_inv_of_mul_eq_one_right bz).symm
  constructor
  · intro i
    fin_cases i
    · exact ex
    · exact ey
  · intro i
    fin_cases i
    · rw [eq] at ht
      change G (r (traceFrobT D)) = p (f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobT V)))
      rw [at',map_mul,map_mul]
      exact ht
    · exact eq
#print axioms transport_vertical_compare
end Q484.Crystal
