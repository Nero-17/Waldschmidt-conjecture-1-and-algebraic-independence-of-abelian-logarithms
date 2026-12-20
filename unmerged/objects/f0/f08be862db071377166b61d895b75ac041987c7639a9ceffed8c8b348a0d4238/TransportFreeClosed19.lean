import Q484.CrystalFull.TransportFreeEndpoint19
namespace Q484.CrystalFull
open Q484.Crystal DividedPowerAlgebra Polynomial KaehlerDifferential
universe u v
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
noncomputable section
variable {R U B : Type u} [CommRing R] [CommRing U] [CommRing B]
  [Algebra R U] [Algebra R B] {I : Ideal U} {d : DividedPowers I}
  {N : ℕ} {L : Type u} {E : PrimitiveSystem R B U L}
  {pos : 0 < N} {hs : (N : U) = 0}
  {C : Type v} [CommRing C] [Algebra R C]

def freeFormPull (a : B →ₐ[R] C) : Ω[B⁄R] →ₗ[R] Ω[C⁄R] :=
  letI : Algebra B C := a.toRingHom.toAlgebra
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  (KaehlerDifferential.map R R B C).restrictScalars R

theorem freeFormPull_pair (a : B →ₐ[R] C) (x y : B) :
    freeFormPull a (x • D R B y) = a x • D R C (a y) := by
  letI : Algebra B C := a.toRingHom.toAlgebra
  letI : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  change KaehlerDifferential.map R R B C (x • D R B y) = _
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul C]
  rfl

theorem freeEndpointClosedAlong (H : TraceChartSystem E I d pos hs) (k i : L)
    (g : C →ₐ[R] DividedPowerAlgebra U U) (a b : B →ₐ[R] C)
    (ha : g.comp a = (IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
    (hb : g.comp b = ((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
    (z : C) (ω η : Ω[B⁄R]) (h :
      let F := (transportMixedPullExists ((transportFreeDerivative U).choose.restrictScalars R) g).choose
      F (D R C z + freeFormPull b ω) = F (freeFormPull a η)) :
    (transportFreeDerivative U).choose (g z) +
      (transportMixedPullExists ((transportFreeDerivative U).choose.restrictScalars R)
        (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))).choose ω = 0 := by
  let δ := (transportFreeDerivative U).choose
  let F := (transportMixedPullExists (δ.restrictScalars R) g).choose
  have hf := (transportMixedPullExists (δ.restrictScalars R) g).choose_spec
  have hz : F (D R C z) = δ (g z) := by
    have e := hf 1 z
    rw [one_smul,map_one,one_mul] at e
    exact e
  have h₁ : F (freeFormPull a η) = 0 := by
    refine kahler_add_ext (F.comp (freeFormPull a)) 0 ?_ η
    intro x y
    change F (freeFormPull a (x • D R B y)) = 0
    rw [freeFormPull_pair, show ∀ x y, F (x • D R C y) = g x * δ (g y) from hf]
    change g (a x) * δ ((g.comp a) y) = 0
    rw [ha]
    change g (a x) * δ (algebraMap U _ (E.f i y)) = 0
    rw [Derivation.map_algebraMap, mul_zero]
  have h₂ : F (freeFormPull b ω) =
      (transportMixedPullExists (δ.restrictScalars R)
        (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))).choose ω := by
    rw [← hb]
    refine kahler_add_ext (F.comp (freeFormPull b)) _ ?_ ω
    intro x y
    rw [LinearMap.comp_apply,freeFormPull_pair,
      (transportMixedPullExists (δ.restrictScalars R) (g.comp b)).choose_spec]
    exact hf _ _
  have e : F (D R C z + freeFormPull b ω) = F (freeFormPull a η) := h
  rw [map_add,hz,h₁,h₂] at e
  exact e
theorem freeEndpointClosed (H : TraceChartSystem E I d pos hs) (k i : L)
    (g : C →ₐ[R] DividedPowerAlgebra U U) (a b : B →ₐ[R] C)
    (ha : g.comp a = (IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
    (hb : g.comp b = ((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
    (z : C) (ω η : Ω[B⁄R]) (h : D R C z + freeFormPull b ω = freeFormPull a η) :
    (transportFreeDerivative U).choose (g z) +
      (transportMixedPullExists ((transportFreeDerivative U).choose.restrictScalars R)
        (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))).choose ω = 0 := by
  apply freeEndpointClosedAlong H k i g a b ha hb z ω η
  dsimp only
  rw [h]
#print axioms freeEndpointClosed
end
end Q484.CrystalFull

