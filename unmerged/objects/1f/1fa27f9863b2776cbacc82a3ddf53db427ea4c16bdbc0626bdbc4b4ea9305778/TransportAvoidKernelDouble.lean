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
          let V : Type u := Localization.Away B
          let JW : Type u := Localization.Away (traceTransportOverlapMap W B)
          let U : Type u := Localization.Away d
          let S : Type u := Localization.Away (R:=JW) (algebraMap W.CoordinateRing JW d)
          ∃ a : Algebra V JW, letI : Algebra V JW := a
            ∃ z : Algebra U S, letI : Algebra U S := z
              IsScalarTower k V JW ∧ IsScalarTower (pdInfinityRing W) V JW ∧
              IsLocalization.Away (algebraMap (pdInfinityRing W) V (traceFrobZ W)) JW ∧
              IsLocalization.Away (traceFrobZ W * B) JW ∧ IsLocalization.Away (traceFrobY W * e) JW ∧
              IsScalarTower k U S ∧ IsScalarTower W.CoordinateRing U S ∧
              IsLocalization.Away (algebraMap W.CoordinateRing U (traceFrobY W * e)) S ∧
              IsLocalization.Away ((traceFrobY W * e) * d) S ∧
    ∃ (wl : W.CoordinateRing →ₐ[k] U) (wr : pdInfinityRing W →ₐ[k] V)
      (wh : pdAffineIntersection W →ₐ[k] S),
      (∀ x, wh (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = @algebraMap U S _ _ z (wl x)) ∧
      (∀ x, wh (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = algebraMap JW S (algebraMap V JW (wr x))) ∧
      ∃ G : S →ₐ[k] E.toAffine.FunctionField, Function.Injective G ∧
        (∀ x, G (algebraMap JW S (algebraMap W.CoordinateRing JW x)) = f (algebraMap W.CoordinateRing (pdAffineIntersection W) x)) ∧ ∀ x, G (wh x) = pull (f x) := by
  obtain ⟨c,h⟩ := transport_vertical_special_maps E A β T g
  refine ⟨c,?_⟩
  intro W i
  obtain ⟨avoid,B,e,d,n,cp,cd,eq,pull,f,hp,hf,fx,fy,maps⟩ := h i
  refine ⟨avoid,B,e,d,n,cp,cd,eq,pull,f,hp,hf,fx,fy,?_⟩
  intro V JW U S
  have hu : IsUnit (traceTransportOverlapMap W (traceFrobZ W)) := by
    letI := trace_transport_overlap_localization W
    exact IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.root (pdInfinityPolynomial W))
  letI : IsLocalization.Away (algebraMap W.CoordinateRing (pdAffineIntersection W) e) JW :=
    transport_away_nil (traceTransportOverlapMap W B) _ _ (hu.pow n)
      (by rw [eq,sub_self]; exact isNilpotent_zero)
  letI hj : IsLocalization.Away (traceFrobY W * e) JW :=
    IsLocalization.Away.mul' (pdAffineIntersection W) JW (traceFrobY W) e
  obtain ⟨a,z,i1,i2,i3,i4,j1,j2,j3,j4⟩ := transport_double_rings W B e d hj
  refine ⟨a,z,i1,i2,i3,i4,hj,j1,j2,j3,j4,?_⟩
  obtain ⟨l,r,w,hl,hr,G,hG,eg,gw⟩ := maps (V:=V) (JW:=JW) (U:=U) (S:=S)
  exact ⟨l,r,w,hl,hr,G,hG,eg,gw⟩
#print axioms transport_vertical_double
end Q484.Crystal
