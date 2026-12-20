import Q484.Crystal.ExceptionNeroCupN7Det
import Q484.Crystal.ExceptionNeroCupN7Tower
namespace Q484.Crystal.NeroFirstCopy
open WeierstrassCurve Module
set_option maxHeartbeats 9000000
inductive CupLayerColumns23 {R : Type} [CommRing R] (b d : R × R) : Prop where
  | mk (W M : WeierstrassCurve.Affine R) [W.IsElliptic] [M.IsElliptic]
    {L N A : Type} {J : Ideal R} {n : ℕ}
    (Q : PrimitiveCover R M.CoordinateRing (pdInfinityRing M) (pdAffineIntersection M) (W.CoordinateRing) (pdInfinityRing W) (pdAffineIntersection W) L N A)
    (i : L) (j : N) (g : DividedPowers J) (real : Q.realized g n)
    (nil : ∀ t ∈ J.map (algebraMap R (pdAffineIntersection W)), IsNilpotent t)
    (a : (W.CoordinateRing)ˣ) (c : (pdInfinityRing W)ˣ)
    (cong : Q.both.f (Q.l i) (pdLocY M (pdAffineIntersection M)) * algebraMap (pdInfinityRing W) (pdAffineIntersection W) (c : (pdInfinityRing W)) -
      pdLocY W (pdAffineIntersection W) * algebraMap (W.CoordinateRing) (pdAffineIntersection W) (a : (W.CoordinateRing)) ∈ J.map (algebraMap R (pdAffineIntersection W)))
    (one : Q.homologyMap i j ((traceTransportBasis M).equiv (1,0)) = (traceTransportBasis W).equiv b)
    (two : Q.homologyMap i j ((traceTransportBasis M).equiv (0,1)) = (traceTransportBasis W).equiv d) :

    CupLayerColumns23 b d

theorem cupLayerColumns23_det {R : Type} [CommRing R] {b d : R × R}
    (h : CupLayerColumns23 b d) : (-3 : R) * (b.1*d.2-b.2*d.1) = -3 := by
  cases h with
  | @mk W M _ _ L N A J n Q i j g real nil a c cong one two =>
    exact cupN7_det W M Q i j g real nil a c cong b d one two

theorem cupDetTower23 {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (J : Ideal R) [IsHausdorff J R] (b d : R × R)
    (layers : ∀ n : ℕ, let q := Ideal.Quotient.mk (J^(n+1));
      CupLayerColumns23 (q b.1,q b.2) (q d.1,q d.2)) :
    b.1*d.2-b.2*d.1 = 1 := by
  apply cupN7_lift J
  intro n
  rw [map_sub,map_mul,map_mul]
  exact cupLayerColumns23_det (layers n)

theorem cupChosenRows23 {R K H ι : Type} [CommRing R] [IsDomain R] [CharZero R]
    [Field K] [AddCommGroup H] [Module K H] {Z : ι → Type}
    [∀ l, AddCommGroup (Z l)] [∀ l, Module K (Z l)]
    (f : ∀ l, Basis (Fin 2) K (Z l)) (y : ∀ l, H ≃ₗ[K] Z l)
    (e : (K × K) ≃ₗ[K] H) (σ : R →+* K) (J : Ideal R) [IsHausdorff J R]
    (b d : ι → R × R)
    (one : ∀ l, ((f l).repr (y l (e (1,0))) 0, (f l).repr (y l (e (1,0))) 1) =
      (σ (b l).1,σ (b l).2))
    (two : ∀ l, ((f l).repr (y l (e (0,1))) 0, (f l).repr (y l (e (0,1))) 1) =
      (σ (d l).1,σ (d l).2))
    (layers : ∀ l (n : ℕ), let q := Ideal.Quotient.mk (J^(n+1));
      CupLayerColumns23 (q (b l).1,q (b l).2) (q (d l).1,q (d l).2)) :
    ∀ l, (f l).repr (y l (e (1,0))) 0 * (f l).repr (y l (e (0,1))) 1 -
      (f l).repr (y l (e (1,0))) 1 * (f l).repr (y l (e (0,1))) 0 = 1 := by
  intro l
  have h := congrArg σ (cupDetTower23 J (b l) (d l) (layers l))
  rw [map_sub,map_mul,map_mul,map_one] at h
  rw [(Prod.mk.inj (one l)).1,(Prod.mk.inj (one l)).2,
    (Prod.mk.inj (two l)).1,(Prod.mk.inj (two l)).2]
  exact h
#print axioms cupDetTower23
#print axioms cupChosenRows23
end Q484.Crystal.NeroFirstCopy
