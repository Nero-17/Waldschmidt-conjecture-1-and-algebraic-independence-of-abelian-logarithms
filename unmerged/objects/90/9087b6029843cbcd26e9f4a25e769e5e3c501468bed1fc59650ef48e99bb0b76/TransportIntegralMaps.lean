import Q484.CrystalFull.TransportIntegralMapsCharts
namespace Q484.Crystal
universe u
variable {R U V H L : Type u} [CommRing R] [CommRing U] [CommRing V] [CommRing H]
  [CommRing L] [Algebra R U] [Algebra R V] [Algebra R H] [Algebra R L]
  [Algebra U H] [Algebra V H] [IsScalarTower R U H] [IsScalarTower R V H]
set_option maxHeartbeats 1400000
theorem transport_integral_maps (W : WeierstrassCurve.Affine R)
    (iA : W.CoordinateRing →ₐ[R] L) (iB : pdInfinityRing W →ₐ[R] L)
    (iC : pdAffineIntersection W →ₐ[R] L)
    (ia : ∀ x, iC (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = iA x)
    (ib : ∀ x, iC (algebraMap (pdInfinityRing W) (pdAffineIntersection W) x) = iB x)
    (jU : U →ₐ[R] L) (jV : V →ₐ[R] L) (jH : H →ₐ[R] L)
    (iu : Function.Injective jU) (iv : Function.Injective jV) (ih : Function.Injective jH)
    (ju : ∀ x, jH (algebraMap U H x) = jU x) (jv : ∀ x, jH (algebraMap V H x) = jV x)
    (xx : iA (traceFrobX W) ∈ Set.range jU) (yy : iA (traceFrobY W) ∈ Set.range jU)
    (tt : iB (traceFrobT W) ∈ Set.range jV) (zz : iB (traceFrobZ W) ∈ Set.range jV) :
    ∃ (f : W.CoordinateRing →ₐ[R] U) (g : pdInfinityRing W →ₐ[R] V)
      (h : pdAffineIntersection W →ₐ[R] H),
      (∀ x, h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = algebraMap U H (f x)) ∧
      (∀ y, h (algebraMap (pdInfinityRing W) (pdAffineIntersection W) y) = algebraMap V H (g y)) ∧
      (∀ x, jU (f x) = iA x) ∧ (∀ x, jV (g x) = iB x) ∧ (∀ x, jH (h x) = iC x) := by
  obtain ⟨f,hf⟩ := transport_integral_maps_affine W iA jU iu xx yy
  obtain ⟨g,hg⟩ := transport_integral_maps_infinity W iB jV iv tt zz
  let a := (IsScalarTower.toAlgHom R U H).comp f
  have yz : iA (traceFrobY W) * iB (traceFrobZ W) = 1 := by
    have hz := congrArg iC (pdOverlapIso_coordinates W).2.2.2
    rw [map_mul,pdLocY,ia,map_one] at hz
    rw [← ib]
    exact hz
  have unit : IsUnit (a (traceFrobY W)) := by
    refine ⟨⟨_,algebraMap V H (g (traceFrobZ W)),?_,?_⟩,rfl⟩
    all_goals first | rw [mul_comm (algebraMap V H (g (traceFrobZ W)))] | skip
    all_goals
      apply ih
      change jH (algebraMap U H (f (traceFrobY W)) * _) = _
      rw [map_mul,ju,jv,hf,hg,yz,map_one]
  let F : pdAffineIntersection W →+* H :=
    IsLocalization.Away.lift (traceFrobY W) (g:=a.toRingHom) unit
  have eq (x : W.CoordinateRing) : F (algebraMap W.CoordinateRing (pdAffineIntersection W) x) = a x :=
    IsLocalization.Away.lift_eq (traceFrobY W) (g:=a.toRingHom) unit x
  let h : pdAffineIntersection W →ₐ[R] H :=
    { F with
      commutes' := fun x => by
        change F (algebraMap R (pdAffineIntersection W) x) = _
        rw [IsScalarTower.algebraMap_apply R W.CoordinateRing (pdAffineIntersection W),eq,a.commutes] }
  have left (x) : h (algebraMap W.CoordinateRing (pdAffineIntersection W) x) =
      algebraMap U H (f x) := eq x
  have e : jH.comp h = iC := by
    apply IsLocalization.algHom_ext (Submonoid.powers (traceFrobY W))
    apply AlgHom.ext
    intro x
    change jH (h (algebraMap W.CoordinateRing (pdAffineIntersection W) x)) =
      iC (algebraMap W.CoordinateRing (pdAffineIntersection W) x)
    rw [left,ju,hf,ia]
  have both (x) : jH (h x) = iC x := DFunLike.congr_fun e x
  refine ⟨f,g,h,left,?_,hf,hg,both⟩
  intro y
  apply ih
  rw [both,ib,jv,hg]
#print axioms transport_integral_maps
end Q484.Crystal
