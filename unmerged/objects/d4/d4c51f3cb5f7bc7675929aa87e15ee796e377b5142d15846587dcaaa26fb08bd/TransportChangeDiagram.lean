import Q484.CrystalFull.TransportChangeOverlap

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {R : Type u} [CommRing R] (E : WeierstrassCurve R) (v : VariableChange R)
noncomputable section
local notation "B" => WeierstrassCurve.Affine.CoordinateRing (WeierstrassCurve.toAffine E)
local notation "C" => pdInfinityRing (WeierstrassCurve.toAffine E)
local notation "T" => pdAffineIntersection (WeierstrassCurve.toAffine E)
local notation "W" => WeierstrassCurve.toAffine (v • E)
def transportChangeDen := transportDen v (traceFrobT E.toAffine) (traceFrobZ E.toAffine)
set_option maxHeartbeats 3200000

theorem transport_change_coprime :
    IsCoprime (traceFrobZ E.toAffine) (transportChangeDen E v) :=
  transport_change_cover E v _ _ (trace_transport_frob_basis_infinity E.toAffine)

variable (V S : Type u) [CommRing V] [CommRing S] [Algebra R V] [Algebra R S]
    [Algebra C V] [Algebra C S] [Algebra T S] [Algebra B S] [Algebra V S]
    [IsScalarTower R C V] [IsScalarTower R C S] [IsScalarTower R B S]
    [IsScalarTower R T S] [IsScalarTower R V S]
    [IsScalarTower C T S] [IsScalarTower B T S] [IsScalarTower C V S]
    [IsLocalization.Away (transportChangeDen E v) V]

theorem transport_change_diagram :
    ∃ (f : (W).CoordinateRing →ₐ[R] B) (g : pdInfinityRing W →ₐ[R] V)
      (h : pdAffineIntersection W →ₐ[R] S),
      f (traceFrobX W) = (algebraMap R B (↑v.u⁻¹ : R))^2*(traceFrobX E.toAffine-algebraMap R B v.r) ∧
      f (traceFrobY W) = (algebraMap R B (↑v.u⁻¹ : R))^3*
        (traceFrobY E.toAffine-algebraMap R B v.s*(traceFrobX E.toAffine-algebraMap R B v.r)-
          algebraMap R B v.t) ∧
      (∀ a, h (algebraMap (W).CoordinateRing (pdAffineIntersection W) a) = algebraMap B S (f a)) ∧
      ∀ b, h (traceTransportOverlapMap W b) = algebraMap V S (g b) := by
  obtain ⟨f,fx,fy⟩ := transport_change_affine E v _ _ (trace_transport_frob_basis_affine E.toAffine)
  let d := transportChangeDen E v
  let w : V := IsLocalization.Away.invSelf d
  have hw : algebraMap C V d * w = 1 := IsLocalization.Away.mul_invSelf d
  have hd : transportDen v (pdInfX E.toAffine V) (pdInfZ E.toAffine V) * w = 1 := by
    simpa only [d,transportChangeDen,transportDen,pdInfX,pdInfZ,traceFrobT,traceFrobZ,
      map_mul,map_sub,map_one,map_pow,← IsScalarTower.algebraMap_apply] using hw
  obtain ⟨g,gt,gz⟩ := transport_change_infinity E v _ _ _ (pdInfEquation E.toAffine V) hd
  obtain ⟨tx,yz⟩ := trace_transport_overlap_coordinates E.toAffine
  have ts : pdInfX E.toAffine S = pdLocX E.toAffine S * pdInfZ E.toAffine S := by
    simpa only [pdInfX,pdInfZ,pdLocX,map_mul,← IsScalarTower.algebraMap_apply] using
      congrArg (algebraMap T S) tx
  have zs : pdLocY E.toAffine S * pdInfZ E.toAffine S = 1 := by
    simpa only [pdInfZ,pdLocY,map_mul,map_one,← IsScalarTower.algebraMap_apply] using
      congrArg (algebraMap T S) yz
  have ws : transportDen v (pdInfX E.toAffine S) (pdInfZ E.toAffine S) * algebraMap V S w = 1 := by
    simpa only [pdInfX,pdInfZ,transportDen,map_mul,map_pow,map_one,map_sub,
      ← IsScalarTower.algebraMap_apply] using congrArg (algebraMap V S) hd
  refine ⟨f,g,?_⟩
  suffices ∃ h : pdAffineIntersection W →ₐ[R] S,
      (∀ a, h (algebraMap (W).CoordinateRing (pdAffineIntersection W) a) = algebraMap B S (f a)) ∧
      ∀ b, h (traceTransportOverlapMap W b) = algebraMap V S (g b) by
    obtain ⟨h,hl,hr⟩ := this
    exact ⟨h,fx,fy,hl,hr⟩
  refine transport_change_overlap E v _ _ _ _ _ ts zs ws
    ((IsScalarTower.toAlgHom R B S).comp f) ((IsScalarTower.toAlgHom R V S).comp g) ?_ ?_ ?_ ?_
  · change algebraMap B S (f _) = _
    rw [fx]
    simp only [map_mul,map_pow,map_sub,← IsScalarTower.algebraMap_apply]
    <;> rfl
  · change algebraMap B S (f _) = _
    rw [fy]
    simp only [map_mul,map_pow,map_sub,← IsScalarTower.algebraMap_apply]
    <;> rfl
  · change algebraMap V S (g _) = _
    rw [gt]
    simp only [pdInfX,pdInfZ,map_mul,map_pow,map_sub,← IsScalarTower.algebraMap_apply]
  · change algebraMap V S (g _) = _
    rw [gz]
    simp only [pdInfZ,map_mul,← IsScalarTower.algebraMap_apply]

end
end Q484.Crystal


