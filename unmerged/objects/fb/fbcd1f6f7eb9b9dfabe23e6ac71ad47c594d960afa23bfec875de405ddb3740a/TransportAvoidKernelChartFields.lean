import Q484.CrystalFull.TransportAvoidKernelChartDescent
import Q484.CrystalFull.TransportLiftSquareFractionBase
import Q484.CrystalFull.TransportAvoidKernelChartAction
namespace Q484.Crystal
universe u
variable {R S k U X : Type u} [CommRing R] [CommRing S] [Field k] [CommRing U] [CommRing X]
  [Algebra R S] [Algebra R U] [Algebra S X]
set_option maxHeartbeats 1500000
theorem transport_vertical_chart_fields (W : WeierstrassCurve.Affine R)
    (V : WeierstrassCurve.Affine S) (eq : W.map (algebraMap R S) = V)
    [Algebra W.CoordinateRing U] [IsScalarTower R W.CoordinateRing U]
    [Algebra V.CoordinateRing X] [IsScalarTower S V.CoordinateRing X]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (D : V.CoordinateRing) [IsLocalization.Away D X]
    (hd : (traceCurveExtension W S).affine d ≍ D)
    (ρ : S →+* k)
    (l : W.CoordinateRing →ₐ[R] U) (m : V.CoordinateRing →ₐ[S] X)
    {M : Type*} [Field M] (i : U →+* M) (I : X →+* M) (inj : Function.Injective I)
    (base : ∀ z, i (algebraMap W.CoordinateRing U z) =
      I (algebraMap V.CoordinateRing X (eq ▸ (traceCurveExtension W S).affine z)))
    (hx : i (l (traceFrobX W)) = I (m (traceFrobX V)))
    (hy : i (l (traceFrobY W)) = I (m (traceFrobY V)))
    (c : R) (E : WeierstrassCurve k) (β : E.toAffine.Point → E.toAffine.Point)
    (act : TraceChartAction ρ
      (fun b => if b then pdLocY V X + algebraMap S X (algebraMap R S c) else pdLocX V X)
      (fun b => if b then m (traceFrobY V) + algebraMap S X (algebraMap R S c) else m (traceFrobX V))
      E E β) :
    TraceChartAction (ρ.comp (algebraMap R S))
      (fun b => if b then pdLocY W U + algebraMap R U c else pdLocX W U)
      (fun b => if b then l (traceFrobY W) + algebraMap R U c else l (traceFrobX W))
      E E β := by
  subst V
  obtain rfl := eq_of_heq hd
  obtain ⟨j,hj,_⟩ := transport_fraction_base (S := S) (U := U) (X := X)
    (traceCurveExtension W S).affine d _ rfl
  have he : I.comp j = i := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro z
    change I (j (algebraMap W.CoordinateRing U z)) = i _
    rw [hj,base]
  have pull (z : U) : I (j z) = i z := DFunLike.congr_fun he z
  exact transport_vertical_chart_descend W _ rfl d _ HEq.rfl ρ j hj l m
    (inj ((pull _).trans hx)) (inj ((pull _).trans hy)) c E β act
#print axioms transport_vertical_chart_fields
end Q484.Crystal
