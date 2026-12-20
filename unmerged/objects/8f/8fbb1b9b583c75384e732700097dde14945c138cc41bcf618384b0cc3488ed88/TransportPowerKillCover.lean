import Q484.CrystalFull.TransportLiftSquareFinite
import Q484.Crystal.TraceTransportCurveLevel
namespace Q484.Crystal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R}
private def pkUnopRing (B : Type u) [CommRing B] : Bᵐᵒᵖ →+* B where
  toFun := MulOpposite.unop
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := mul_comm (MulOpposite.unop b) (MulOpposite.unop a)

local instance pkRightModule (B : Type u) [CommRing B] [Algebra R B] :
    Module Bᵐᵒᵖ (KaehlerDifferential R B) :=
  Module.compHom _ (pkUnopRing B)

local instance pkCentral (B : Type u) [CommRing B] [Algebra R B] :
    IsCentralScalar B (KaehlerDifferential R B) := ⟨fun _ _ => rfl⟩

local instance pkTower (B : Type u) [CommRing B] [Algebra R B] :
    IsScalarTower R Bᵐᵒᵖ (KaehlerDifferential R B) where
  smul_assoc r b x := by
    change (r • MulOpposite.unop b) • x = r • (MulOpposite.unop b • x)
    exact smul_assoc _ _ _


variable {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]

set_option maxHeartbeats 6000000 in
theorem transportPowerKillCover (W : WeierstrassCurve.Affine R) [W.IsElliptic]
    (g : DividedPowers D₀) (m : R) (hm : D₀ = Ideal.span {m})
    {p n : ℕ} (hp : p.Prime) (hn : (p : R)^n = 0)
    (q : ℕ) (x y : X) (t z : Y)
    (compat : algebraMap Y Z t = algebraMap X Z x * algebraMap Y Z z)
    (unit : algebraMap X Z y * algebraMap Y Z z = 1)
    (a b : W.CoordinateRing →ₐ[R] X) (c d : pdInfinityRing W →ₐ[R] Y)
    (ha : let π := Ideal.Quotient.mk (D₀.map (algebraMap R X))
      π (a (traceFrobX W)) = π (x^q) ∧ π (a (traceFrobY W)) = π (y^q))
    (hb : let π := Ideal.Quotient.mk (D₀.map (algebraMap R X))
      π (b (traceFrobX W)) = π (x^q) ∧ π (b (traceFrobY W)) = π (y^q))
    (hc : let π := Ideal.Quotient.mk (D₀.map (algebraMap R Y))
      π (c (traceFrobT W)) = π (t^q) ∧ π (c (traceFrobZ W)) = π (z^q))
    (hd : let π := Ideal.Quotient.mk (D₀.map (algebraMap R Y))
      π (d (traceFrobT W)) = π (t^q) ∧ π (d (traceFrobZ W)) = π (z^q)) :
    ∃ H : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
        X Y Z (ULift.{u} Bool) (ULift.{u} Bool) ((ULift.{u} Bool) ⊕ (ULift.{u} Bool)),
      H.realized g (p^n) ∧ H.left.f ⟨false⟩ = a ∧ H.left.f ⟨true⟩ = b ∧
      H.right.f ⟨false⟩ = c ∧ H.right.f ⟨true⟩ = d := by
  let f : (ULift.{u} Bool) → W.CoordinateRing →ₐ[R] X := fun i => if i.down then b else a
  let h : (ULift.{u} Bool) → pdInfinityRing W →ₐ[R] Y := fun i => if i.down then d else c
  have u (i : (ULift.{u} Bool)) :
      (W.map (algebraMap R X)).Equation (f i (traceFrobX W)) (f i (traceFrobY W)) := by
    have eq := trace_transport_frob_basis_affine W
    rw [WeierstrassCurve.Affine.equation_iff] at eq ⊢
    simpa only [WeierstrassCurve.Affine.map, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      map_add, map_mul, map_sub, map_pow, map_zero, AlgHom.commutes] using congrArg (f i) eq
  have v (i : (ULift.{u} Bool)) : pdInfinityEq W (h i (traceFrobT W)) (h i (traceFrobZ W)) = 0 := by
    simpa only [pdInfinityEq, Algebra.algebraMap_self_apply, WeierstrassCurve.Affine.map,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_add, map_mul, map_sub, map_pow,
      map_zero, AlgHom.commutes] using congrArg (h i) (trace_transport_frob_basis_infinity W)
  letI := trace_transport_overlap_localization W
  obtain ⟨H,hl,hr,_,real⟩ :=
    trace_transport_plane_level (S := Z) (T := pdAffineIntersection W) W g m hm hp hn q x y t z compat unit
      (fun i => f i (traceFrobX W)) (fun i => f i (traceFrobY W))
      (fun i => h i (traceFrobT W)) (fun i => h i (traceFrobZ W)) u v
      (fun i => by rcases i with ⟨_|_⟩; exact ha; exact hb) (fun i => by rcases i with ⟨_|_⟩; exact hc; exact hd)
      (trace_transport_overlap_coordinates W).1 (trace_transport_overlap_coordinates W).2
  exact ⟨H,real,trace_transport_u_ext W _ _ (hl ⟨false⟩).1 (hl ⟨false⟩).2,
    trace_transport_u_ext W _ _ (hl ⟨true⟩).1 (hl ⟨true⟩).2,
    trace_infinity_ext W _ _ (hr ⟨false⟩).1 (hr ⟨false⟩).2,
    trace_infinity_ext W _ _ (hr ⟨true⟩).1 (hr ⟨true⟩).2⟩

#print axioms transportPowerKillCover
end
end Q484.Crystal
