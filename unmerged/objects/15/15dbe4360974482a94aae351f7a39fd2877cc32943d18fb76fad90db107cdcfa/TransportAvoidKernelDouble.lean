import Q484.CrystalFull.TransportAvoidKernelSpecialMaps
import Q484.CrystalFull.TransportLiftSquareRings
namespace Q484.Crystal
open Q484.CrystalFull
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 6500000
theorem transport_vertical_double {ι : Type*} [Finite ι] (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : ι → AddMonoid.End E.toAffine.Point) (T : ι → Bool × Bool → MvPolynomial Bool k)
    (g : ∀ i, represents E (T i) (β i)) :
    ∃ c : k, let W := (transportVertical c • E).toAffine
      ∀ i, (∀ P, P ≠ 0 → β i P = 0 →
        affineCoords E.toAffine P true - c ≠ 0 ∧ affineCoords E.toAffine (-P) true - c ≠ 0) ∧
      ∃ (B : pdInfinityRing W) (e d : W.CoordinateRing) (n : ℕ),
        IsCoprime (traceFrobZ W) B ∧ IsCoprime (traceFrobY W * e) d ∧
        traceTransportOverlapMap W B =
          (algebraMap W.CoordinateRing (pdAffineIntersection W) e)^3 * traceTransportOverlapMap W (traceFrobZ W)^n ∧
        ∃ (pull : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
          (f : pdAffineIntersection W →ₐ[k] E.toAffine.FunctionField),
          tracePullEval A (β i) pull ∧ Function.Injective f ∧
          f (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobX W)) = traceGenericX E.toAffine ∧
          f (algebraMap W.CoordinateRing (pdAffineIntersection W) (traceFrobY W)) =
            traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField c ∧
          ∃ (V JW U S : Type u) (_ : CommRing V) (_ : CommRing JW) (_ : CommRing U) (_ : CommRing S)
   (_ : Algebra k V) (_ : Algebra k JW) (_ : Algebra k U) (_ : Algebra k S)
   (_ : Algebra W.CoordinateRing JW) (_ : Algebra (pdInfinityRing W) JW) (_ : Algebra V JW)
   (_ : Algebra (pdAffineIntersection W) JW) (_ : Algebra (pdInfinityRing W) V)
   (_ : IsScalarTower k V JW) (_ : IsScalarTower k W.CoordinateRing JW) (_ : IsScalarTower k (pdInfinityRing W) JW) (_ : IsScalarTower k (pdAffineIntersection W) JW) (_ : IsScalarTower k (pdInfinityRing W) V)
   (_ : IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW)
   (_ : IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW) (_ : IsScalarTower (pdInfinityRing W) V JW)
   (_ : Algebra V S) (_ : Algebra W.CoordinateRing S) (_ : Algebra U S) (_ : Algebra JW S) (_ : Algebra W.CoordinateRing U)
   (_ : IsScalarTower k V S) (_ : IsScalarTower k W.CoordinateRing S) (_ : IsScalarTower k U S)
   (_ : IsScalarTower k JW S) (_ : IsScalarTower k W.CoordinateRing U)
   (_ : IsScalarTower V JW S) (_ : IsScalarTower W.CoordinateRing JW S) (_ : IsScalarTower W.CoordinateRing U S)
   (_ : IsLocalization.Away (traceFrobZ W * B) JW) (_ : IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) JW) (_ : IsLocalization.Away (traceFrobY W * e) JW) (_ : IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * e)) S) (_ : IsLocalization.Away B V) (_ : IsLocalization.Away d U) (_ : IsLocalization.Away ((traceFrobY W * e)*d) S),
    ∃ (wl : W.CoordinateRing →ₐ[k] U) (wr : pdInfinityRing W →ₐ[k] V)
      (wh : pdAffineIntersection W →ₐ[k] S),
      (∀ x, wh (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U S (wl x)) ∧
      (∀ x, wh (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = algebraMap V S (wr x)) ∧
      ∃ G : S →ₐ[k] E.toAffine.FunctionField, Function.Injective G ∧
        (∀ x, G (algebraMap W.CoordinateRing S x) = f (algebraMap W.CoordinateRing (pdAffineIntersection W) x)) ∧ ∀ x, G (wh x) = pull (f x) := by
  obtain ⟨c,h⟩ := transport_vertical_special_maps E A β T g
  refine ⟨c,?_⟩
  intro W i
  obtain ⟨avoid,B,e,d,n,cp,cd,eq,pull,f,hp,hf,fx,fy,maps⟩ := h i
  refine ⟨avoid,B,e,d,n,cp,cd,eq,pull,f,hp,hf,fx,fy,?_⟩
  let V := Localization.Away B
  let JW := Localization.Away (traceTransportOverlapMap W B)
  let U := Localization.Away d
  let S := Localization.Away (algebraMap W.CoordinateRing JW d)
  have hu : IsUnit (traceTransportOverlapMap W (traceFrobZ W)) := by
    letI := trace_transport_overlap_localization W
    exact IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.root (pdInfinityPolynomial W))
  letI : IsLocalization.Away (algebraMap W.CoordinateRing (pdAffineIntersection W) e) JW :=
    transport_away_nil (traceTransportOverlapMap W B) _ _ (hu.pow n)
      (by rw [eq,sub_self]; exact isNilpotent_zero)
  letI hj : IsLocalization.Away (traceFrobY W * e) JW :=
    IsLocalization.Away.mul' (pdAffineIntersection W) JW (traceFrobY W) e
  obtain ⟨a,z,i1,i2,i3,i4,j1,j2,j3,j4⟩ := transport_double_rings W B e d hj
  letI : Algebra V JW := a
  letI : Algebra U S := z
  refine ⟨V,JW,U,S,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,?_⟩
  obtain ⟨l,r,w,hl,hr,G,hG,eg,gw⟩ := maps (V:=V) (JW:=JW) (U:=U) (S:=S)
  exact ⟨l,r,w,hl,hr,G,hG,eg,gw⟩
#print axioms transport_vertical_double
end Q484.Crystal
