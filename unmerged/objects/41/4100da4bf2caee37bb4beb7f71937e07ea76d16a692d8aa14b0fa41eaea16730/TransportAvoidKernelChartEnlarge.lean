import Q484.CrystalFull.TransportAvoidKernelChartClear
import Q484.CrystalFull.TransportIntegralInjectAway
namespace Q484.Crystal
universe u
variable {R S U M : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra R S]
  [CommRing U] [Algebra R U] [Field M] [Algebra R M] [Algebra S M]
set_option maxHeartbeats 2200000

theorem transport_vertical_chart_enlarge
    (tower : ∀ r, algebraMap R M r = algebraMap S M (algebraMap R S r))
    (finj : Function.Injective (algebraMap R M))
    (clear : ∀ s : S, ∃ r t : R, r ≠ 0 ∧ algebraMap R S r * s = algebraMap R S t)
    (W : WeierstrassCurve.Affine R) [Algebra W.CoordinateRing U] [IsScalarTower R W.CoordinateRing U]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (F : U →ₐ[R] M) (inj : Function.Injective (F.toRingHom.comp (algebraMap W.CoordinateRing U))) :
    let V := W.map (algebraMap R S)
    let e := (traceCurveExtension W S).affine d
    let X := Localization.Away e
    ∃ (j : U →+* X) (I : X →ₐ[S] M), Function.Injective I ∧
      (∀ z, j (algebraMap W.CoordinateRing U z) =
        algebraMap V.CoordinateRing X ((traceCurveExtension W S).affine z)) ∧
      ∀ z, I (j z) = F z := by
  intro V e X
  letI : IsScalarTower R S M := IsScalarTower.of_algebraMap_eq tower
  obtain ⟨a,ha⟩ := transport_source_affine (S := S) W
    (IsScalarTower.toAlgHom R W.CoordinateRing U) F
  have ia : Function.Injective a := by
    apply (injective_iff_map_eq_zero a).mpr
    intro z hz
    obtain ⟨r,hr,w,hw⟩ := transport_vertical_chart_clear clear W z
    have h := congrArg a hw
    rw [map_mul,hz,mul_zero,ha] at h
    have hw0 : w = 0 := inj (h.symm.trans (map_zero _).symm)
    rw [hw0,map_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_left (by
      rw [IsScalarTower.algebraMap_apply R S V.CoordinateRing]
      intro h0
      have e0 := congrArg a h0
      rw [a.commutes,map_zero,← IsScalarTower.algebraMap_apply R S M] at e0
      exact hr (finj (e0.trans (map_zero _).symm)))
  have ne : a e ≠ 0 := by
    unfold e
    rw [ha]
    exact ((IsLocalization.Away.algebraMap_isUnit d (S := U)).map F).ne_zero
  obtain ⟨I,iI,hI⟩ := transport_integral_away a ia e ne X
  obtain ⟨j,hj,_⟩ := transport_fraction_base (S := S) (U := U) (X := X)
    (traceCurveExtension W S).affine d e rfl
  refine ⟨j,I,iI,hj,?_⟩
  have eq : I.toRingHom.comp j = F.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro z
    change I (j (algebraMap W.CoordinateRing U z)) = F _
    rw [hj,hI,ha]
    rfl
  exact fun z => DFunLike.congr_fun eq z
#print axioms transport_vertical_chart_enlarge
end Q484.Crystal
