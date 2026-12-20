import Q484.CrystalFull.TransportFreeClosed19

namespace Q484.CrystalFull
open KaehlerDifferential
noncomputable section
variable {R C S : Type*} [CommRing R] [CommRing C] [CommRing S]
    [Algebra R C] [Algebra R S] {J : Ideal C}

def freePDRelations (R : Type*) [CommRing R] [Algebra R C] (d : DividedPowers J) :
    Submodule C Ω[C⁄R] :=
  Submodule.span C {w | ∃ (x : C) (_ : x ∈ J) (n : ℕ),
    w = D R C (d.dpow (n+1) x) - d.dpow n x • D R C x}

theorem freePDRelationsKill (d : DividedPowers J) (δ : Derivation R S S) (g : C →ₐ[R] S)
    (hd : ∀ x ∈ J, ∀ n : ℕ, δ (g (d.dpow (n+1) x)) = g (d.dpow n x) * δ (g x))
    (v w : Ω[C⁄R]) (h : v - w ∈ freePDRelations R d) :
    (transportMixedPullExists δ g).choose v = (transportMixedPullExists δ g).choose w := by
  let F := (transportMixedPullExists δ g).choose
  have hf : ∀ x y, F (x • D R C y) = g x * δ (g y) :=
    (transportMixedPullExists δ g).choose_spec
  have kill (t : Ω[C⁄R]) (ht : t ∈ freePDRelations R d) : ∀ c : C, F (c • t) = 0 := by
    unfold freePDRelations at ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x,hx,n,rfl⟩ := ht
      intro c
      rw [smul_sub,map_sub,smul_smul,hf,hf,hd x hx n,map_mul,mul_assoc,sub_self]
    | zero => intro c; rw [smul_zero,map_zero]
    | add x y _ _ hx hy => intro c; rw [smul_add,map_add,hx c,hy c,add_zero]
    | smul a x _ hx => intro c; rw [smul_smul,hx]
  have e := kill _ h 1
  rw [one_smul,map_sub,sub_eq_zero] at e
  exact e
#print axioms freePDRelationsKill
end
end Q484.CrystalFull

namespace Q484.CrystalFull
open Q484.Crystal DividedPowerAlgebra Polynomial KaehlerDifferential
universe u v
variable {R U B : Type u} [CommRing R] [CommRing U] [CommRing B]
  [Algebra R U] [Algebra R B] {I : Ideal U} {d : DividedPowers I}
  {N : ℕ} {L : Type u} {E : PrimitiveSystem R B U L}
  {pos : 0 < N} {hs : (N : U) = 0}
  {C : Type v} [CommRing C] [Algebra R C] {J : Ideal C}

theorem freeEndpointPDClosed (H : TraceChartSystem E I d pos hs) (k i : L)
    (g : C →ₐ[R] DividedPowerAlgebra U U) (a b : B →ₐ[R] C)
    (ha : g.comp a = (IsScalarTower.toAlgHom R U (DividedPowerAlgebra U U)).comp (E.f i))
    (hb : g.comp b = ((freePath pos hs).restrictScalars R).comp (H.atlas.path k))
    (z : C) (ω η : Ω[B⁄R]) (e : DividedPowers J)
    (hd : ∀ x ∈ J, ∀ n : ℕ, (transportFreeDerivative U).choose (g (e.dpow (n+1) x)) =
       g (e.dpow n x) * (transportFreeDerivative U).choose (g x))
    (h : D R C z + freeFormPull b ω - freeFormPull a η ∈ freePDRelations R e) :
    (transportFreeDerivative U).choose (g z) +
      (transportMixedPullExists ((transportFreeDerivative U).choose.restrictScalars R)
        (((freePath pos hs).restrictScalars R).comp (H.atlas.path k))).choose ω = 0 := by
  exact freeEndpointClosedAlong H k i g a b ha hb z ω η
    (freePDRelationsKill e ((transportFreeDerivative U).choose.restrictScalars R) g hd _ _ h)
#print axioms freeEndpointPDClosed
end Q484.CrystalFull
