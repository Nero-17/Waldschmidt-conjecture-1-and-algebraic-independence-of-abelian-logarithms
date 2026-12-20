import Q484.CrystalFull.TransportIntegralReductionReference
import Q484.CrystalFull.TransportAvoidKernelLocalPair
namespace Q484.Crystal
open Polynomial WeierstrassCurve.Affine
universe u
set_option maxHeartbeats 3200000
theorem integral_reduce_inj {A U V : Type u} [CommRing A] [CommRing U] [CommRing V]
    [Algebra A U] (d : A) [IsLocalization.Away d U] (g : U →+* V)
    (h : Function.Injective (g.comp (algebraMap A U))) : Function.Injective g := by
  apply (injective_iff_map_eq_zero g).mpr
  intro x hx
  obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers d) x
  change x * algebraMap A U s.val = algebraMap A U p at hs
  have eq := congrArg g hs
  rw [map_mul,hx,zero_mul] at eq
  have hp : p = 0 := h (eq.symm.trans (map_zero _).symm)
  rw [hp,map_zero] at hs
  exact (IsLocalization.map_units U s).mul_left_inj.mp (by rw [hs,zero_mul])

theorem integral_reduce_pair {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L]
    (W : WeierstrassCurve.Affine k)
    (f : pdAffineIntersection (W.map (algebraMap k K)) →ₐ[K] L) (hf : Function.Injective f) :
    Function.Injective (traceCurveExtension W K).affine ∧
    Function.Injective (traceCurveExtension W K).infinity := by
  let j := CoordinateRing.map W (algebraMap k K)
  let V := W.map (algebraMap k K)
  let i : W.CoordinateRing →ₐ[k] V.CoordinateRing :=
    { j with
      commutes' := fun a => by
        change j (algebraMap k W.CoordinateRing a) = _
        rw [IsScalarTower.algebraMap_apply k k[X] W.CoordinateRing,
          IsScalarTower.algebraMap_apply k K V.CoordinateRing,
          IsScalarTower.algebraMap_apply K K[X] V.CoordinateRing]
        have h := CoordinateRing.map_smul (W' := W) (algebraMap k K) (C a) 1
        rw [map_C,map_one,Algebra.smul_def,Algebra.smul_def,mul_one,mul_one] at h
        exact h }
  let t := traceCurveExtension W K
  have e : t.affine = i := by
    apply trace_transport_u_ext W
    · rw [t.x]
      change CoordinateRing.mk V (C X) = j (CoordinateRing.mk W (C X))
      unfold j
      rw [CoordinateRing.map_mk,map_C]
      change CoordinateRing.mk V (C X) = CoordinateRing.mk V (C (Polynomial.map (algebraMap k K) X))
      rw [Polynomial.map_X]
    · rw [t.y]
      change CoordinateRing.mk V X = j (CoordinateRing.mk W X)
      unfold j
      rw [CoordinateRing.map_mk,map_X]
  have inj : Function.Injective t.affine := by
    rw [e]
    exact CoordinateRing.map_injective (algebraMap k K).injective
  have hboth : Function.Injective t.both := by
    apply integral_reduce_inj (traceFrobY W) t.both.toRingHom
    intro a b h
    change t.both (algebraMap _ _ a) = t.both (algebraMap _ _ b) at h
    rw [t.left,t.left] at h
    exact inj ((transport_vertical_both V f hf).1 (congrArg f h))
  refine ⟨inj,?_⟩
  intro a b h
  apply ((pdOverlapIso W).symm.injective.comp (transport_infinity_injective W (pdInfinityIntersection W)))
  apply hboth
  change t.both (traceTransportOverlapMap W a) = t.both (traceTransportOverlapMap W b)
  rw [t.right,t.right]; exact congrArg (traceTransportOverlapMap V) h
#print axioms integral_reduce_pair
end Q484.Crystal
