import Q484.CrystalFull.TransportAvoidKernelCompare
import Q484.CrystalFull.TransportAvoidKernelNonzero
import Q484.CrystalFull.TransportAvoidKernelNatural
namespace Q484.Crystal
open Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 5000000
theorem transport_vertical_integral (E : WeierstrassCurve k) [E.IsElliptic]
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
    {X Y : Type u} [CommRing X] [CommRing Y] [Algebra k X] [Algebra k Y]
    [Algebra V.CoordinateRing X] [Algebra (pdInfinityRing V) Y]
    (l' : V.CoordinateRing →ₐ[k] X) (r' : pdInfinityRing V →ₐ[k] Y)
    (F : X →ₐ[k] E.toAffine.FunctionField) (G : Y →ₐ[k] E.toAffine.FunctionField)
    (hF : Function.Injective F) (hG : Function.Injective G)
    (ef : ∀ x, F (algebraMap V.CoordinateRing X x) = f (algebraMap V.CoordinateRing (pdAffineIntersection V) x))
    (eg : ∀ x, G (algebraMap (pdInfinityRing V) Y x) = f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) x))
    (fl : ∀ x, F (l' x) = p (f (algebraMap V.CoordinateRing (pdAffineIntersection V) x)))
    (gr : ∀ x, G (r' x) = p (f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) x)))
    (g : L →+* X) (m : R →+* Y)
    (hg : ∀ P : MvPolynomial (Fin 2) B,
      g (algebraMap D.CoordinateRing L (MvPolynomial.eval₂Hom (algebraMap B D.CoordinateRing)
        ![traceFrobX D,traceFrobY D] P)) =
      algebraMap V.CoordinateRing X (MvPolynomial.eval₂Hom (algebraMap k V.CoordinateRing)
        ![traceFrobX V,traceFrobY V] (MvPolynomial.map ρ P)))
    (hm : ∀ P : MvPolynomial (Fin 2) B,
      m (algebraMap (pdInfinityRing D) R (MvPolynomial.eval₂Hom (algebraMap B (pdInfinityRing D))
        ![traceFrobT D,traceFrobZ D] P)) =
      algebraMap (pdInfinityRing V) Y (MvPolynomial.eval₂Hom (algebraMap k (pdInfinityRing V))
        ![traceFrobT V,traceFrobZ V] (MvPolynomial.map ρ P)))
    (act : ∀ᶠ P in cofinite, ∀ h : L →+* k,
      (∀ a, h (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing a)) = ρ a) →
      h (pdLocX D L) = affineCoords E.toAffine P false →
      h (pdLocY D L) = affineCoords E.toAffine P true - q →
      h (l (traceFrobX D)) = affineCoords E.toAffine (β P) false ∧ h (l (traceFrobY D)) = affineCoords E.toAffine (β P) true - q) :
    (∀ i, g (l (![traceFrobX D,traceFrobY D] i)) = l' (![traceFrobX V,traceFrobY V] i)) ∧
    ∀ i, m (r (![traceFrobT D,traceFrobZ D] i)) = r' (![traceFrobT V,traceFrobZ V] i) := by
  obtain ⟨hc,gs⟩ := transport_vertical_natural ρ _ _ g F f ef hg
  obtain ⟨gc,ms⟩ := transport_vertical_natural ρ _ _ m G f eg hm
  let A₁ := F.toRingHom.comp g
  let A₂ := G.toRingHom.comp m
  have sx : A₁ (pdLocX D L) = f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V)) := gs 0
  have sy : A₁ (pdLocY D L) = f (algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V)) := gs 1
  have st : A₂ (algebraMap (pdInfinityRing D) R (traceFrobT D)) =
      f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobT V)) := ms 0
  have sz : A₂ (algebraMap (pdInfinityRing D) R (traceFrobZ D)) =
      f (algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobZ V)) := ms 1
  have az : algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobY V) *
      algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobZ V) = 1 :=
    (pdOverlapIso_coordinates V).2.2.2
  have at' : algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobT V) =
      algebraMap V.CoordinateRing (pdAffineIntersection V) (traceFrobX V) *
      algebraMap (pdInfinityRing V) (pdAffineIntersection V) (traceFrobZ V) :=
    (pdOverlapIso_coordinates V).2.2.1
  have nc := transport_vertical_nonzero (J:=J) D c A₁ A₂
    (fun x => (hc x).trans (gc x).symm) (by rw [st,sx,sz,at',map_mul]) (by rw [sy,sz,← map_mul,az,map_one])
  obtain ⟨ex,ey⟩ := transport_vertical_compare (J:=J) E A β p hp ρ D c b d l r h hl hr A₁ A₂
    nc hc gc V f q fx fy gs ms act
  exact ⟨fun i => hF ((ex i).trans (fl _).symm),fun i => hG ((ey i).trans (gr _).symm)⟩
#print axioms transport_vertical_integral
end Q484.Crystal
