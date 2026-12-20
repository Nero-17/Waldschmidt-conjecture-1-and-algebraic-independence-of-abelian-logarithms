import Q484.CrystalFull.TransportIntegralReductionField
namespace Q484.Crystal
universe u
open MvPolynomial Filter
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 10000
theorem transport_geo_direct (E : WeierstrassCurve k) [E.IsElliptic]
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
    [IsLocalization.Away c J]
    [IsLocalization.Away (algebraMap (pdInfinityRing D) R (traceFrobZ D)) J]
    (V : WeierstrassCurve.Affine k) (f : pdAffineIntersection V →ₐ[k] E.toAffine.FunctionField)
    (q : k)
    (fx : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V)) = traceGenericX E.toAffine)
    (fy : f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V)) =
      traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField q)
    (F : L →+* E.toAffine.FunctionField) (G : R →+* E.toAffine.FunctionField)
    (hg : ∀ P : MvPolynomial (Fin 2) B,
      F (algebraMap D.CoordinateRing L (MvPolynomial.eval₂Hom (algebraMap B D.CoordinateRing)
        ![traceFrobX D,traceFrobY D] P)) =
      f (algebraMap V.CoordinateRing (pdAffineIntersection V) (MvPolynomial.eval₂Hom (algebraMap k V.CoordinateRing)
        ![traceFrobX V,traceFrobY V] (MvPolynomial.map ρ P))))
    (hm : ∀ P : MvPolynomial (Fin 2) B,
      G (algebraMap (pdInfinityRing D) R (MvPolynomial.eval₂Hom (algebraMap B (pdInfinityRing D))
        ![traceFrobT D,traceFrobZ D] P)) =
      f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (MvPolynomial.eval₂Hom (algebraMap k (pdInfinityRing V))
        ![traceFrobT V,traceFrobZ V] (MvPolynomial.map ρ P))))
    (act : ∀ᶠ P in cofinite, ∀ h : L →+* k,
      (∀ a, h (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing a)) = ρ a) →
      h (pdLocX D L) = affineCoords E.toAffine P false →
      h (pdLocY D L) = affineCoords E.toAffine P true - q →
      h (l (traceFrobX D)) = affineCoords E.toAffine (β P) false ∧ h (l (traceFrobY D)) = affineCoords E.toAffine (β P) true - q) :
    (∀ i, F (l (![traceFrobX D,traceFrobY D] i)) =
      p (f (algebraMap V.CoordinateRing (pdAffineIntersection V) (![traceFrobX V,traceFrobY V] i)))) ∧
    ∀ i, G (r (![traceFrobT D,traceFrobZ D] i)) =
      p (f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (![traceFrobT V,traceFrobZ V] i))) := by
  have hc (x : B) : F (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing x)) =
      algebraMap k E.toAffine.FunctionField (ρ x) := by
    have h := hg (MvPolynomial.C x)
    simp only [eval₂Hom_C,map_C,← IsScalarTower.algebraMap_apply k V.CoordinateRing (pdAffineIntersection V),f.commutes] at h
    exact h
  have gc (x : B) : G (algebraMap (pdInfinityRing D) R (algebraMap B (pdInfinityRing D) x)) =
      algebraMap k E.toAffine.FunctionField (ρ x) := by
    have h := hm (MvPolynomial.C x)
    simp only [eval₂Hom_C,map_C,← IsScalarTower.algebraMap_apply k (pdInfinityRing V) (pdAffineIntersection V),f.commutes] at h
    exact h
  have gs (i : Fin 2) : F (algebraMap D.CoordinateRing L (![traceFrobX D,traceFrobY D] i)) =
      f (algebraMap V.CoordinateRing (pdAffineIntersection V) (![traceFrobX V,traceFrobY V] i)) := by
    simpa only [map_X,eval₂Hom_X'] using hg (MvPolynomial.X i)
  have ms (i : Fin 2) : G (algebraMap (pdInfinityRing D) R (![traceFrobT D,traceFrobZ D] i)) =
      f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (![traceFrobT V,traceFrobZ V] i)) := by
    simpa only [map_X,eval₂Hom_X'] using hm (MvPolynomial.X i)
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
  have nc := transport_vertical_nonzero (J:=J) D c F G
    (fun x => (hc x).trans (gc x).symm) (by rw [st,sx,sz,at',map_mul]) (by rw [sy,sz,← map_mul,az,map_one])
  exact transport_vertical_compare (J:=J) E A β p hp ρ D c b d l r h hl hr F G nc hc gc V f q fx fy gs ms act
#print axioms transport_geo_direct
end Q484.Crystal
