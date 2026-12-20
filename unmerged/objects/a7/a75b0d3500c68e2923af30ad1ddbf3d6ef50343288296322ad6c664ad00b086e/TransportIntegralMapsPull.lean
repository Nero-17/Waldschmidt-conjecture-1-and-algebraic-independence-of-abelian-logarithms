import Q484.CrystalFull.TransportIntegralMapsRange
namespace Q484.Crystal
universe u
variable {R U L : Type u} [CommRing R] [CommRing U] [Field L]
  [Algebra R U] [Algebra R L]
variable {V J H : Type u} [CommRing V] [CommRing J] [CommRing H]
  [Algebra R V] [Algebra R J] [Algebra R H]
  [Algebra U H] [Algebra V H] [Algebra J H] [Algebra V J]
  [IsScalarTower R U H] [IsScalarTower R V H] [IsScalarTower R J H]
  [IsScalarTower V J H]
set_option maxHeartbeats 1800000
theorem transport_integral_maps_pull (W : WeierstrassCurve.Affine R)
    [Algebra W.CoordinateRing J] [Algebra W.CoordinateRing H]
    [Algebra (pdInfinityRing W) J] [Algebra (pdInfinityRing W) V]
    [Algebra (pdAffineIntersection W) J]
    [IsScalarTower R (pdAffineIntersection W) J]
    [IsScalarTower W.CoordinateRing (pdAffineIntersection W) J]
    [IsScalarTower (pdInfinityRing W) (pdAffineIntersection W) J]
    [IsScalarTower (pdInfinityRing W) V J] [IsScalarTower W.CoordinateRing J H]
    [Algebra W.CoordinateRing U] [IsScalarTower R W.CoordinateRing H]
    [IsScalarTower W.CoordinateRing U H]
    (i : W.CoordinateRing →ₐ[R] L) (g : pdInfinityRing W →ₐ[R] L)
    (f : pdAffineIntersection W →ₐ[R] L)
    (ia : ∀ x, f (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = i x)
    (ib : ∀ x, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = g x)
    (hi : Function.Injective i) (hg : Function.Injective g)
    (B : pdInfinityRing W) (C D : W.CoordinateRing)
    [IsLocalization.Away B V] [IsLocalization.Away D U] [IsLocalization.Away (C*D) H]
    (hn : i (C*D) ≠ 0) (m : L →ₐ[R] L)
    (hx : i D * m (i (traceFrobX W)) ∈ i.range)
    (hy : i D * m (i (traceFrobY W)) ∈ i.range)
    (ht : g B * m (g (traceFrobT W)) ∈ g.range)
    (hz : g B * m (g (traceFrobZ W)) ∈ g.range) :
    ∃ (a : W.CoordinateRing →ₐ[R] U) (b : pdInfinityRing W →ₐ[R] V)
      (h : pdAffineIntersection W →ₐ[R] H),
      (∀ x, h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U H (a x)) ∧
      (∀ y, h (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y) = algebraMap V H (b y)) ∧
      ∃ (jU : U →ₐ[R] L) (jV : V →ₐ[R] L) (jH : H →ₐ[R] L),
      Function.Injective jU ∧ Function.Injective jV ∧ Function.Injective jH ∧
      (∀ x, jU (algebraMap W.CoordinateRing U x) = i x) ∧
      (∀ y, jV (algebraMap (pdInfinityRing W) V y) = g y) ∧
      (∀ x, jU (a x) = m (i x)) ∧ (∀ y, jV (b y) = m (g y)) ∧ (∀ z, jH (h z) = m (f z)) := by
  obtain ⟨jH,ih,he⟩ := transport_integral_away i hi (C*D) hn H
  let jU := jH.comp (IsScalarTower.toAlgHom R U H)
  let jV := jH.comp (IsScalarTower.toAlgHom R V H)
  have hu (x) : jU (algebraMap W.CoordinateRing U x) = i x := by
    change jH (algebraMap U H (algebraMap W.CoordinateRing U x)) = i x
    rw [← IsScalarTower.algebraMap_apply W.CoordinateRing U H,he]
  have hv (y) : jV (algebraMap (pdInfinityRing W) V y) = g y :=
    transport_integral_maps_right (J:=J) (V:=V) W i g f ia ib jH he y
  have iu := transport_integral_local_injective D jU i hi hu
  have iv := transport_integral_local_injective B jV g hg hv
  obtain ⟨a,b,h,ha,hb,pa,pb,ph⟩ := transport_integral_maps W (m.comp i) (m.comp g)
    (m.comp f) (fun x => congrArg m (ia x)) (fun y => congrArg m (ib y))
    jU jV jH iu iv ih (fun _ => rfl) (fun _ => rfl)
    (transport_integral_maps_range i jU hu D _ hx)
    (transport_integral_maps_range i jU hu D _ hy)
    (transport_integral_maps_range g jV hv B _ ht)
    (transport_integral_maps_range g jV hv B _ hz)
  exact ⟨a,b,h,ha,hb,jU,jV,jH,iu,iv,ih,hu,hv,pa,pb,ph⟩
#print axioms transport_integral_maps_pull
end Q484.Crystal
