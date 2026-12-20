import Q484.CrystalFull.TransportAvoidKernelGerm
import Q484.CrystalFull.TransportAvoidKernelDense
namespace Q484.Crystal
open Filter
universe u
variable {k : Type u} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
set_option maxHeartbeats 2200000
theorem transport_vertical_action (E : WeierstrassCurve k) [E.IsElliptic]
    [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
    (β : AddMonoid.End E.toAffine.Point)
    (p : E.toAffine.FunctionField →ₐ[k] E.toAffine.FunctionField)
    (hp : tracePullEval A β p)
    {B L : Type u} [CommRing B] [CommRing L] (ρ : B →+* k)
    (D : WeierstrassCurve.Affine B) [Algebra D.CoordinateRing L]
    (d : D.CoordinateRing) [IsLocalization.Away d L]
    (F : L →+* E.toAffine.FunctionField)
    (hc : ∀ x, F (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing x)) =
      algebraMap k E.toAffine.FunctionField (ρ x))
    (c : k)
    (sx : F (pdLocX D L) = traceGenericX E.toAffine)
    (sy : F (pdLocY D L) = traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField c)
    (x y : L)
    (act : ∀ᶠ P in cofinite, ∀ h : L →+* k,
      (∀ a, h (algebraMap D.CoordinateRing L (algebraMap B D.CoordinateRing a)) = ρ a) →
      h (pdLocX D L) = affineCoords E.toAffine P false →
      h (pdLocY D L) = affineCoords E.toAffine P true - c →
      h x = affineCoords E.toAffine (β P) false ∧ h y = affineCoords E.toAffine (β P) true - c) :
    F x = p (traceGenericX E.toAffine) ∧
    F y = p (traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField c) := by
  letI : Infinite E.toAffine.Point := infinite_affine_points _
  have a : ∀ᶠ P in cofinite,
      (A.F P (F x)).coeff 0 = (A.F P (p (traceGenericX E.toAffine))).coeff 0 ∧
      (A.F P (F y)).coeff 0 = (A.F P (p (traceGenericY E.toAffine - algebraMap k E.toAffine.FunctionField c))).coeff 0 := by
    unfold tracePullEval at hp
    filter_upwards [transport_vertical_germ E A ρ D d F hc,trace_atlas_eval A,hp,act] with P h e r t
    obtain ⟨g,cg,hg⟩ := h
    have ex : g (pdLocX D L) = affineCoords E.toAffine P false := by rw [hg,sx,e.1]
    have ey : g (pdLocY D L) = affineCoords E.toAffine P true - c := by
      rw [hg,sy,map_sub,(A.F P).commutes,HahnSeries.coeff_sub,e.2,LaurentSeries.algebraMap_apply,
        HahnSeries.C_apply,HahnSeries.coeff_single_same]
    obtain ⟨tx,ty⟩ := t g cg ex ey
    rw [← hg,← hg,tx,ty,r.1,map_sub,p.commutes,map_sub,(A.F P).commutes,HahnSeries.coeff_sub,
      r.2,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_same]
    exact ⟨rfl,rfl⟩
  exact ⟨trace_function_injective A.F A.regular (Germ.coe_eq.mpr (a.mono fun _ h => h.1)),
    trace_function_injective A.F A.regular (Germ.coe_eq.mpr (a.mono fun _ h => h.2))⟩
#print axioms transport_vertical_action
end Q484.Crystal
