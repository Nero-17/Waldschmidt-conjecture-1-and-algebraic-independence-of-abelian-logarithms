import Q484.Crystal.TraceTransportFrobSpec
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
set_option Elab.async false
set_option maxHeartbeats 3500000

theorem transportMixedPrism {L M G : Type*} [AddCommGroup G]
    (e : L → M → G) (a : L → L → G) (b : M → M → G)
    (left : ∀ i k j, e k j = a i k + e i j)
    (right : ∀ i j m, e i j = e i m + b j m)
    (i : L) (j : M) (k : L) (m : M) :
    e k m - e i j = a i k - b j m := by
  rw [left i k m,right i j m]
  abel

theorem transportEdgePrism {J G : Type*} [AddCommGroup G]
    (e : J → J → G) (triangle : ∀ i j k, e i k = e i j + e j k)
    (i j k m : J) : e k m - e i j = e j m - e i k := by
  have h := (triangle i k m).symm.trans (triangle i j m)
  rw [sub_eq_sub_iff_add_eq_add]
  exact (add_comm _ _).trans (h.trans (add_comm _ _))

universe u
variable {R : Type u} [CommRing R] {I : Ideal R} {g : DividedPowers I} {N q : ℕ}
    {A W : WeierstrassCurve.Affine R}

theorem transportFrobMixedPrism (P : TraceFrobAction g N A W q)
    (i : TraceFrobU I A W q) (j : TraceFrobV I A W q)
    (k : TraceFrobU I A W q) (m : TraceFrobV I A W q)
    (x : Ω[W.CoordinateRing⁄R]) (y : Ω[pdInfinityRing W⁄R]) (z : pdAffineIntersection W)
    (h : kahlerTotalNext R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) ((x,y),z) = 0) :
    (P.cover.oneMap k m ((x,y),z)).2 - (P.cover.oneMap i j ((x,y),z)).2 =
      algebraMap A.CoordinateRing (pdAffineIntersection A) (P.cover.left.integral i k x) -
      algebraMap (pdInfinityRing A) (pdAffineIntersection A) (P.cover.right.integral j m y) ∧
    P.cover.homologyMap k m = P.cover.homologyMap i j := by
  refine ⟨?_,P.cover.homology_independent i j k m⟩
  let u := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) x
  let v := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) y
  change u - v - D R (pdAffineIntersection W) z = 0 at h
  have he := P.cover.both.Id (P.cover.l i) (P.cover.l k) z
  rw [← sub_eq_zero.mp h,map_sub] at he
  have ht := transportEdgePrism (fun a b => P.cover.both.integral a b v)
    (fun a b c => P.cover.both.triangle a b c v) (P.cover.l i) (P.cover.r j) (P.cover.l k) (P.cover.r m)
  rw [← P.cover.li,← P.cover.ri]
  change P.cover.both.f (P.cover.l k) z - P.cover.both.integral (P.cover.l k) (P.cover.r m) v -
    (P.cover.both.f (P.cover.l i) z - P.cover.both.integral (P.cover.l i) (P.cover.r j) v) =
      P.cover.both.integral (P.cover.l i) (P.cover.l k) u - P.cover.both.integral (P.cover.r j) (P.cover.r m) v
  rw [sub_sub_sub_comm,← he,ht]
  abel
#print axioms transportMixedPrism
#print axioms transportEdgePrism
#print axioms transportFrobMixedPrism
end Q484.CrystalFull
