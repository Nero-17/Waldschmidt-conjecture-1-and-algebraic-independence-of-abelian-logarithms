import Q484.CrystalFull.TransportAvoidKernelFaithful
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 4000000
theorem transport_vertical_local_pair (W : WeierstrassCurve.Affine k)
    (f : pdAffineIntersection W →ₐ[k] K) (hf : Function.Injective f)
    (pull : K →ₐ[k] K) (b : pdInfinityRing W) (d : W.CoordinateRing)
   {V JW U S : Type u} [CommRing V] [CommRing JW] [CommRing U] [CommRing S]
   [Algebra k V] [Algebra k JW] [Algebra k U] [Algebra k S]
   [Algebra W.CoordinateRing JW] [Algebra (pdInfinityRing W) JW] [Algebra V JW]
   [Algebra (pdAffineIntersection W) JW] [Algebra (pdInfinityRing W) V]
   [IsScalarTower k (pdAffineIntersection W) JW] [IsScalarTower k (pdInfinityRing W) V]
   [IsScalarTower W.CoordinateRing (pdAffineIntersection W) JW]
   [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) JW] [IsScalarTower (pdInfinityRing W) V JW]
   [Algebra V S] [Algebra W.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W.CoordinateRing U]
   [IsScalarTower k V S] [IsScalarTower k W.CoordinateRing S] [IsScalarTower k U S]
   [IsScalarTower k JW S] [IsScalarTower k W.CoordinateRing U]
   [IsScalarTower V JW S] [IsScalarTower W.CoordinateRing JW S] [IsScalarTower W.CoordinateRing U S]
   [IsLocalization.Away b V] [IsLocalization.Away d U]
    (l : W.CoordinateRing →ₐ[k] U) (r : pdInfinityRing W →ₐ[k] V) (w : pdAffineIntersection W →ₐ[k] S)
    (hl : ∀ x, w (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U S (l x))
    (hr : ∀ x, w (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = algebraMap V S (r x))
    (G : S →ₐ[k] K)
    (eg : ∀ x, G (algebraMap W.CoordinateRing S x) = f (algebraMap W.CoordinateRing (pdAffineIntersection W) x))
    (gw : ∀ x, G (w x) = pull (f x)) :
    ∃ (F : U →ₐ[k] K) (H : V →ₐ[k] K), Function.Injective F ∧ Function.Injective H ∧
      (∀ x, F (algebraMap W.CoordinateRing U x) = f (algebraMap W.CoordinateRing (pdAffineIntersection W) x)) ∧
      (∀ x, H (algebraMap (pdInfinityRing W) V x) = f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x)) ∧
      (∀ x, F (l x) = pull (f (algebraMap W.CoordinateRing (pdAffineIntersection W) x))) ∧
      ∀ x, H (r x) = pull (f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x)) := by
  let F := G.comp (IsScalarTower.toAlgHom k U S)
  let H := G.comp (IsScalarTower.toAlgHom k V S)
  let t := (IsScalarTower.toAlgHom k JW S).comp (IsScalarTower.toAlgHom k (pdAffineIntersection W) JW)
  have gt : G.comp t = f := by
    apply transport_vertical_ext (traceFrobY W)
    intro x
    change G (algebraMap JW S (algebraMap (pdAffineIntersection W) JW
      (algebraMap W.CoordinateRing (pdAffineIntersection W) x))) = _
    rw [← IsScalarTower.algebraMap_apply W.CoordinateRing (pdAffineIntersection W) JW,
      ← IsScalarTower.algebraMap_apply W.CoordinateRing JW S,eg]
  have ef (x) : F (algebraMap W.CoordinateRing U x) = f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) := by
    change G (algebraMap U S (algebraMap W.CoordinateRing U x)) = _
    rw [← IsScalarTower.algebraMap_apply,eg]
  have eh (x) : H (algebraMap (pdInfinityRing W) V x) = f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) := by
    change G (algebraMap V S (algebraMap (pdInfinityRing W) V x)) = _
    rw [IsScalarTower.algebraMap_apply V JW S,← IsScalarTower.algebraMap_apply (pdInfinityRing W) V JW,
      IsScalarTower.algebraMap_apply (pdInfinityRing W) (pdAffineIntersection W) JW]
    exact DFunLike.congr_fun gt _
  obtain ⟨li,ri⟩ := transport_vertical_both W f hf
  refine ⟨F,H,transport_vertical_faithful d F ?_,transport_vertical_faithful b H ?_,ef,eh,?_,?_⟩
  · exact fun x y e => li ((ef x).symm.trans (e.trans (ef y)))
  · exact fun x y e => ri ((eh x).symm.trans (e.trans (eh y)))
  · exact fun x => (congrArg G (hl x).symm).trans (gw _)
  · exact fun x => (congrArg G (hr x).symm).trans (gw _)
#print axioms transport_vertical_local_pair
end Q484.Crystal
