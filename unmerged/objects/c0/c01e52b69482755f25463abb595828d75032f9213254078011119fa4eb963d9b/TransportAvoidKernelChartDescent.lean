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
  have base (z : V.CoordinateRing) : g (algebraMap V.CoordinateRing X z) = a z := by
    exact IsLocalization.Away.lift_eq _ (show IsUnit (a.toRingHom ((traceCurveExtension W S).affine d)) from unit) z
  refine ⟨g.toRingHom,fun z => g.commutes z,?_⟩
  have eq : g.toRingHom.comp j = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro z
    change g (j (algebraMap W.CoordinateRing U z)) = f _
    rw [hj,base,ha]
    rfl
  exact fun z => DFunLike.congr_fun eq z
#print axioms transport_vertical_chart_extend
theorem transport_vertical_chart_descend (W : WeierstrassCurve.Affine R)
    (V : WeierstrassCurve.Affine S) (eq : W.map (algebraMap R S) = V)
    [Algebra W.CoordinateRing U] [IsScalarTower R W.CoordinateRing U]
    [Algebra V.CoordinateRing X] [IsScalarTower S V.CoordinateRing X]
    (d : W.CoordinateRing) [IsLocalization.Away d U]
    (D : V.CoordinateRing) [IsLocalization.Away D X]
    (hd : (traceCurveExtension W S).affine d ≍ D)
    (ρ : S →+* k) (j : U →+* X)
    (hj : ∀ z, j (algebraMap W.CoordinateRing U z) =
      algebraMap V.CoordinateRing X (eq ▸ (traceCurveExtension W S).affine z))
    (l : W.CoordinateRing →ₐ[R] U) (m : V.CoordinateRing →ₐ[S] X)
    (hx : j (l (traceFrobX W)) = m (traceFrobX V))
    (hy : j (l (traceFrobY W)) = m (traceFrobY V))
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
  let f := traceCurveExtension W S
  intro P hp h hc hs
  obtain ⟨g,gc,gh⟩ := transport_vertical_chart_extend W d ρ h hc j hj
  have x : j (pdLocX W U) = pdLocX (W.map (algebraMap R S)) X :=
    (hj _).trans (congrArg (algebraMap (W.map (algebraMap R S)).CoordinateRing X) f.x)
  have y : j (pdLocY W U) = pdLocY (W.map (algebraMap R S)) X :=
    (hj _).trans (congrArg (algebraMap (W.map (algebraMap R S)).CoordinateRing X) f.y)
  have v := act P hp g gc (by
    funext b
    rw [← hs]
    cases b <;> simp only [Function.comp_apply,Bool.false_eq_true,if_false,if_true,
      ← x,← y,map_add,gh,gc,hc,RingHom.comp_apply])
  refine ⟨v.1,?_⟩
  rw [← v.2]
  funext b
  cases b <;> simp only [Function.comp_apply,Bool.false_eq_true,if_false,if_true,
    ← hx,← hy,map_add,gh,gc,hc,RingHom.comp_apply]

#print axioms transport_vertical_chart_descend
end Q484.Crystal
