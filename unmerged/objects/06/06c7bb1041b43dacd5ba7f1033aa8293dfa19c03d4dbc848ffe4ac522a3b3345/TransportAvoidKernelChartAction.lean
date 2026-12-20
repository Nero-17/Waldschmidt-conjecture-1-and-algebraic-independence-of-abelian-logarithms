import Q484.CrystalFull.TransportAvoidKernelChart
namespace Q484.Crystal
open Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k]
set_option maxHeartbeats 2200000
theorem transport_vertical_chart_action (E : WeierstrassCurve k) [E.IsElliptic]
    (β : AddMonoid.End E.toAffine.Point)
    {B L : Type u} [CommRing B] [CommRing L] [Algebra B L] (ρ : B →+* k)
    (D : WeierstrassCurve.Affine B) [Algebra D.CoordinateRing L] [IsScalarTower B D.CoordinateRing L]
    (l : D.CoordinateRing →ₐ[B] L) (c : B) (q : k) (hq : ρ c = q)
    (act : TraceChartAction ρ
      (fun b => if b then pdLocY D L + algebraMap B L c else pdLocX D L)
      (fun b => if b then l (traceFrobY D) + algebraMap B L c else l (traceFrobX D))
      E E β) :
    ∀ᶠ P in cofinite, ∀ h : L →+* k,
      (∀ a, h (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing a)) = ρ a) →
      h (pdLocX D L) = affineCoords E.toAffine P false →
      h (pdLocY D L) = affineCoords E.toAffine P true - q →
      h (l (traceFrobX D)) = affineCoords E.toAffine (β P) false ∧
      h (l (traceFrobY D)) = affineCoords E.toAffine (β P) true - q := by
  filter_upwards [show ∀ᶠ P : E.toAffine.Point in cofinite, P ≠ 0 from Set.finite_singleton 0 |>.compl_mem_cofinite] with P hP
  intro h hc hx hy
  have ec (a : B) : h (algebraMap B L a) = ρ a := by
    rw [IsScalarTower.algebraMap_apply B D.CoordinateRing L]
    exact hc a
  have hact := act P hP h ec (by
    funext b
    cases b
    · exact hx
    · change h (pdLocY D L + algebraMap B L c) = _
      rw [map_add,hy,ec,hq,sub_add_cancel])
  refine ⟨congrFun hact.2 false,?_⟩
  have y := congrFun hact.2 true
  change h (l (traceFrobY D) + algebraMap B L c) = _ at y
  rw [map_add,ec,hq] at y
  exact eq_sub_of_add_eq y
#print axioms transport_vertical_chart_action
end Q484.Crystal
