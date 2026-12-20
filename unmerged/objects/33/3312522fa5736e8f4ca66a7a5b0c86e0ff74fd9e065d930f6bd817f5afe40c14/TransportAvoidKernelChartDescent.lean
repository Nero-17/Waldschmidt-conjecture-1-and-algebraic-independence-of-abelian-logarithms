import Q484.CrystalFull.TransportLiftSquareSource
import Q484.CrystalFull.TransportAvoidKernelChartAction
namespace Q484.Crystal
universe u
variable {R S k U X : Type u} [CommRing R] [CommRing S] [Field k] [CommRing U] [CommRing X]
  [Algebra R S] [Algebra R U] [Algebra S X]
set_option maxHeartbeats 1500000
theorem transport_vertical_chart_extend (W : WeierstrassCurve.Affine R)
    [Algebra W.CoordinateRing U] [IsScalarTower R W.CoordinateRing U]
    [Algebra (W.map (algebraMap R S)).CoordinateRing X]
    [IsScalarTower S (W.map (algebraMap R S)).CoordinateRing X]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    [IsLocalization.Away ((traceCurveExtension W S).affine d) X]
    (ρ : S →+* k) (f : U →+* k)
    (hf : ∀ z, f (algebraMap R U z) = ρ (algebraMap R S z))
    (j : U →+* X) (hj : ∀ z, j (algebraMap W.CoordinateRing U z) =
      algebraMap (W.map (algebraMap R S)).CoordinateRing X ((traceCurveExtension W S).affine z)) :
    ∃ g : X →+* k, (∀ a, g (algebraMap S X a) = ρ a) ∧ ∀ z, g (j z) = f z := by
  letI : Algebra S k := ρ.toAlgebra
  letI : Algebra R k := (ρ.comp (algebraMap R S)).toAlgebra
  letI : IsScalarTower R S k := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let p : U →ₐ[R] k := { f with commutes' := hf }
  let V := W.map (algebraMap R S)
  obtain ⟨a,ha⟩ := transport_source_affine (S := S) W
    (IsScalarTower.toAlgHom R W.CoordinateRing U) p
  have unit : IsUnit (a ((traceCurveExtension W S).affine d)) := by
    rw [ha]
    exact (IsLocalization.Away.algebraMap_isUnit d (S := U)).map p
  let g : X →ₐ[S] k := IsLocalization.Away.liftAlgHom _ unit
  have base (z : V.CoordinateRing) : g (algebraMap V.CoordinateRing X z) = a z := by simp [g]
  refine ⟨g.toRingHom,fun z => g.commutes z,?_⟩
  have eq : g.toRingHom.comp j = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    ext z
    change g (j (algebraMap W.CoordinateRing U z)) = f _
    rw [hj,base,ha]
    rfl
  exact fun z => DFunLike.congr_fun eq z
#print axioms transport_vertical_chart_extend
end Q484.Crystal
