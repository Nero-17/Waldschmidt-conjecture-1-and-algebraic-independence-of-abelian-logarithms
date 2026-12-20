import Q484.CrystalFull.TransportOpenFiniteSide
import Q484.CrystalFull.TransportOpenBezoutPair
import Q484.CrystalFull.TransportAvoidKernelCoordinates
import Q484.CrystalFull.TransportAvoidKernelBase
namespace Q484.Crystal
universe u
variable {F : Type u} [Field F] [DecidableEq F] [Infinite F] [IsAlgClosed F]
variable (L : WeierstrassCurve F) [L.IsElliptic] [DecidableEq L.toAffine.FunctionField]
local notation "M" => L.toAffine.FunctionField
set_option maxHeartbeats 2600000
theorem transport_open_vertical_affine (atlas : TraceAtlas L.toAffine) (c : F)
    (V : WeierstrassCurve.Affine F) (eq : V = (transportVertical c • L).toAffine) :
    ∃ p : V.CoordinateRing →ₐ[F] M, Function.Injective p ∧
    p (traceFrobX V) = traceGenericX L.toAffine ∧
    p (traceFrobY V) = traceGenericY L.toAffine - algebraMap F M c := by
  subst V
  let W := (transportVertical c • L).toAffine
  obtain ⟨e,ex,ey⟩ := transport_vertical_coordinates L atlas c
  let p := IsScalarTower.toAlgHom F W.CoordinateRing W.FunctionField
  exact ⟨e.toAlgHom.comp p,e.injective.comp (IsFractionRing.injective W.CoordinateRing W.FunctionField),ex,ey⟩
theorem transport_open_vertical_range (atlas : TraceAtlas L.toAffine) (c : F)
    {O : Type u} [CommRing O] [IsDomain O] [Algebra O F] [Algebra O M]
    (inj : Function.Injective (algebraMap O F))
    (tower : ∀ a : O, algebraMap F M (algebraMap O F a) = algebraMap O M a)
    (W : WeierstrassCurve.Affine O)
    (eq : W.map (algebraMap O F) = (transportVertical c • L).toAffine)
    (hy : traceGenericY L.toAffine - algebraMap F M c ≠ 0) :
    let x := traceGenericX L.toAffine
    let y := traceGenericY L.toAffine - algebraMap F M c
    ∃ (i : W.CoordinateRing →ₐ[O] M) (g : pdInfinityRing W →ₐ[O] M)
      (f : pdAffineIntersection W →ₐ[O] M),
      Function.Injective i ∧ Function.Injective g ∧ Function.Injective f ∧
      (∀ a, f (algebraMap W.CoordinateRing (pdAffineIntersection W) a) = i a) ∧
      (∀ a, f (algebraMap (pdInfinityRing W) (pdAffineIntersection W) a) = g a) ∧
      i (traceFrobX W) = x ∧ i (traceFrobY W) = y ∧
      g (traceFrobT W) = x/y ∧ g (traceFrobZ W) = y⁻¹ ∧
      i.range = Algebra.adjoin O ({x,y} : Set M) ∧
      g.range = Algebra.adjoin O ({x/y,y⁻¹} : Set M) := by
  intro x y
  obtain ⟨p,hp,px,py⟩ := transport_open_vertical_affine L atlas c _ eq
  obtain ⟨i,hi,ix,iy,ri⟩ := transport_open_inject_base W inj p hp tower
  rw [px,py] at ri
  exact transport_integral_full_range_aux W x y i hi (ix.trans px) (iy.trans py) ri hy
#print axioms transport_open_vertical_range
end Q484.Crystal
