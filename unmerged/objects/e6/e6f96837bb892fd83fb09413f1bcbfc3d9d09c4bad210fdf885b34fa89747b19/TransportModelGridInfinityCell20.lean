import Q484.CrystalFull.TransportModelGridInfinityNatural20
import Q484.CrystalFull.TransportArrowMergeSameShift20
namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency true

theorem pdModelGridInfinityCell20 {R U V A : Type u} [CommRing R] [CommRing U]
    [CommRing V] [CommRing A] [Algebra R U] [Algebra R V] [Algebra R A]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    {I : Ideal U} {J : Ideal V} {K : Ideal A}
    {h : DividedPowers I} {d : DividedPowers J} {e : DividedPowers K}
    (F : U →ₐ[R] A) (G : V →ₐ[R] A) (hF : h.IsDPMorphism e F.toRingHom)
    (hG : d.IsDPMorphism e G.toRingHom)
    {N : ℕ} {pos : 0 < N} {hu : (N : U) = 0} {hv : (N : V) = 0} {ha : (N : A) = 0}
    {L M H : Type u} {P : PrimitiveSystem R (pdInfinityRing W) U L}
    {Q : PrimitiveSystem R (pdInfinityRing W) V M}
    {E : PrimitiveSystem R (pdInfinityRing W) A H}
    (p : TraceChartSystem P I h pos hu) (q : TraceChartSystem Q J d pos hv)
    (a : TraceChartSystem E K e pos ha)
    (x y : L) (z w : M) (i j k m : H)
    (hi : F.comp (P.f x) = E.f i) (hk : F.comp (P.f y) = E.f k)
    (hj : G.comp (Q.f z) = E.f j) (hm : G.comp (Q.f w) = E.f m)
    (ω : KaehlerDifferential R (pdInfinityRing W))
    (s s' f : U) (t t' g : V)
    (hf : f = P.integral x y ω + s - s') (hg : g = Q.integral z w ω + t - t') :
    -E.integral k m ω - F s' + G t' - (F f - G g) =
    -E.integral i j ω - F s + G t := by
  rw [hf,hg,map_sub,map_sub,map_add,map_add,
    pdModelGridInfinityNatural20 W F hF p a x y i k hi hk ω,
    pdModelGridInfinityNatural20 W G hG q a z w j m hj hm ω]
  exact Eq.trans (by abel) (arrowMergeSameShift20 E ω i j k m (F s) (G t))
#print axioms pdModelGridInfinityCell20
end Q484.CrystalFull
