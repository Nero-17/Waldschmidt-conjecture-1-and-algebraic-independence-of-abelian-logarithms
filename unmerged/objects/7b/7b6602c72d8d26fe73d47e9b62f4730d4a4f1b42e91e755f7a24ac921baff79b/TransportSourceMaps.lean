import Q484.CrystalFull.TransportSourceOverlap
namespace Q484.Crystal
universe u
variable {R S U V H X Y Z : Type u}
  [CommRing R] [CommRing S] [CommRing U] [CommRing V] [CommRing H]
  [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R S] [Algebra R U] [Algebra R V] [Algebra R H]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra S X] [Algebra S Y] [Algebra S Z]
  [IsScalarTower R S X] [IsScalarTower R S Y] [IsScalarTower R S Z]
  [Algebra U H] [Algebra V H] [Algebra X Z] [Algebra Y Z]
  [IsScalarTower S X Z] [IsScalarTower S Y Z]
set_option maxHeartbeats 2200000
theorem transport_source_maps (W : WeierstrassCurve.Affine R)
    (f : W.CoordinateRing →ₐ[R] U) (g : pdInfinityRing W →ₐ[R] V)
    (h : pdAffineIntersection W →ₐ[R] H)
    (hf : ∀ x, h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U H (f x))
    (hg : ∀ y, h (traceTransportOverlapMap W y) = algebraMap V H (g y))
    (p : U →ₐ[R] X) (q : V →ₐ[R] Y) (t : H →ₐ[R] Z)
    (hp : ∀ x, t (algebraMap U H x) = algebraMap X Z (p x))
    (hq : ∀ y, t (algebraMap V H y) = algebraMap Y Z (q y)) :
    ∃ (al : (W.map (algebraMap R S)).CoordinateRing →ₐ[S] X)
      (ar : pdInfinityRing (W.map (algebraMap R S)) →ₐ[S] Y)
      (ah : pdAffineIntersection (W.map (algebraMap R S)) →ₐ[S] Z),
    (∀ x, ah (algebraMap (W.map (algebraMap R S)).CoordinateRing
      (pdAffineIntersection (W.map (algebraMap R S))) x) = algebraMap X Z (al x)) ∧
    (∀ y, ah (traceTransportOverlapMap (W.map (algebraMap R S)) y) = algebraMap Y Z (ar y)) ∧
    (∀ x, al ((traceCurveExtension W S).affine x) = p (f x)) ∧
    (∀ y, ar ((traceCurveExtension W S).infinity y) = q (g y)) ∧
    (∀ z, ah ((traceCurveExtension W S).both z) = t (h z)) := by
  obtain ⟨al,sf⟩ := transport_source_affine (S:=S) W f p
  obtain ⟨ar,sg⟩ := transport_source_infinity (S:=S) W g q
  obtain ⟨ah,au,av,sh⟩ := transport_source_overlap (S:=S) W
    ((IsScalarTower.toAlgHom S X Z).comp al) ((IsScalarTower.toAlgHom S Y Z).comp ar)
    (t.comp h) (fun x => by simp only [AlgHom.comp_apply,hf,hp,sf]; rfl)
    (fun y => by simp only [AlgHom.comp_apply,hg,hq,sg]; rfl)
  exact ⟨al,ar,ah,au,av,sf,sg,sh⟩
#print axioms transport_source_maps
end Q484.Crystal
