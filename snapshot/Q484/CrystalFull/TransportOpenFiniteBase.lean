import Q484.CrystalFull.TransportIntegralInjectCombine
namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine
variable {R K : Type*} [CommRing R] [IsDomain R] [CommRing K] [IsDomain K] [Algebra R K] 
variable (W : WeierstrassCurve.Affine R)
local notation "V" => (W.map (algebraMap R K))
variable {M : Type*} [Field M] [Algebra R M] [Algebra K M]
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency true
theorem transport_open_inject_base (inj : Function.Injective (algebraMap R K)) (f : (W.map (algebraMap R K)).CoordinateRing →ₐ[K] M) (hf : Function.Injective f) (tower : ∀ a : R, algebraMap K M (algebraMap R K a) = algebraMap R M a) :
    ∃ i : W.CoordinateRing →ₐ[R] M, Function.Injective i ∧
      i (traceFrobX W) = f (traceFrobX V) ∧ i (traceFrobY W) = f (traceFrobY V) ∧
      i.range = Algebra.adjoin R ({f (traceFrobX V),f (traceFrobY V)} : Set M) := by
  let j := CoordinateRing.map W (algebraMap R K)
  have hj (a : R) : j (algebraMap R W.CoordinateRing a) =
      algebraMap K (W.map (algebraMap R K)).CoordinateRing (algebraMap R K a) := by
    rw [IsScalarTower.algebraMap_apply R R[X] W.CoordinateRing,
      IsScalarTower.algebraMap_apply K K[X] (W.map (algebraMap R K)).CoordinateRing]
    have h := CoordinateRing.map_smul (W' := W) (algebraMap R K) (C a) 1
    rw [map_C, map_one, Algebra.smul_def, Algebra.smul_def, mul_one, mul_one] at h
    exact h
  let i : W.CoordinateRing →ₐ[R] M :=
    { f.toRingHom.comp j with
      commutes' := fun a => by
        change f (j (algebraMap R W.CoordinateRing a)) = _
        rw [hj,f.commutes,
          tower] }
  have hx : i (traceFrobX W) = f (traceFrobX V) := by
    change f (j (CoordinateRing.mk W (C X))) =
      f (CoordinateRing.mk V (C X))
    unfold j
    rw [CoordinateRing.map_mk,map_C,show (mapRingHom (algebraMap R K)) X = X from map_X _]
  have hy : i (traceFrobY W) = f (traceFrobY V) := by
    change f (j (CoordinateRing.mk W X)) =
      f (CoordinateRing.mk V X)
    unfold j
    rw [CoordinateRing.map_mk,map_X]
  have hj' : Function.Injective j := CoordinateRing.map_injective (W' := W) inj
  have hi : Function.Injective i := by
    intro x y h
    exact hj' (hf (show f (j x) = f (j y) from h))
  refine ⟨i,hi,hx,hy,?_⟩
  rw [← hx,← hy]
  exact transport_integral_chart_range W.polynomial i
#print axioms transport_open_inject_base

theorem transport_open_inject_source (U : WeierstrassCurve.Affine K)
    (eq : W.map (algebraMap R K) = U)
    (inj : Function.Injective (algebraMap R K))
    (tower : ∀ a : R, algebraMap K M (algebraMap R K a) = algebraMap R M a)
    (f : U.CoordinateRing →ₐ[K] M) (hf : Function.Injective f)
    (x y : M) (hx : f (traceFrobX U) = x) (hy : f (traceFrobY U) = y)
    (ny : y ≠ 0) :
    ∃ (i : W.CoordinateRing →ₐ[R] M) (j : pdInfinityRing W →ₐ[R] M) (w : pdAffineIntersection W →ₐ[R] M),
      Function.Injective i ∧ Function.Injective j ∧ Function.Injective w ∧
      (∀ a, w (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = i a) ∧
      (∀ a, w (algebraMap (pdInfinityRing W) (pdAffineIntersection W) a) = j a) ∧
      i (traceFrobX W) = x ∧ i (traceFrobY W) = y ∧
      j (traceFrobT W) = x/y ∧ j (traceFrobZ W) = y⁻¹ := by
  subst U
  obtain ⟨i,hi,ix,iy,ri⟩ := transport_open_inject_base W inj f hf tower
  rw [hx,hy] at ri
  obtain ⟨m,n,w,hm,hn,hw,ia,ib,mx,my,nt,nz,_,_⟩ :=
    transport_integral_full_range_aux W x y i hi (ix.trans hx) (iy.trans hy) ri ny
  exact ⟨m,n,w,hm,hn,hw,ia,ib,mx,my,nt,nz⟩

#print axioms transport_open_inject_source
end Q484.Crystal
