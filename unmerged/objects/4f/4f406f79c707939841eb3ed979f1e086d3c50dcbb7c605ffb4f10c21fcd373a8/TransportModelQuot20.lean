import Q484.CrystalFull.TransportFreePDClosed19

namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
variable {R C D : Type u} [CommRing R] [CommRing C] [CommRing D]
    [Algebra R C] [Algebra R D] {J : Ideal D}

noncomputable def pdModelDer20 (R : Type u) [CommRing R] [Algebra R D]
    (e : DividedPowers J) : Derivation R D (Ω[D⁄R] ⧸ freePDRelations R e) :=
  (freePDRelations R e).mkQ.compDer (KaehlerDifferential.D R D)

theorem pdModelDer20_gamma (e : DividedPowers J) (x : D) (hx : x ∈ J) (n : ℕ) :
    pdModelDer20 R e (e.dpow (n+1) x) = e.dpow n x • pdModelDer20 R e x := by
  have h : KaehlerDifferential.D R D (e.dpow (n+1) x) -
      e.dpow n x • KaehlerDifferential.D R D x ∈ freePDRelations R e :=
    Submodule.subset_span ⟨x,hx,n,rfl⟩
  have he : (freePDRelations R e).mkQ (KaehlerDifferential.D R D (e.dpow (n+1) x) -
      e.dpow n x • KaehlerDifferential.D R D x) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr h
  rw [map_sub,map_smul,sub_eq_zero] at he
  exact he

theorem pdModelQuot20 (e : DividedPowers J) (a b : C →ₐ[R] D) (t : D) (η ω : Ω[C⁄R])
    (h : ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module D M] [IsScalarTower R D M]
      (δ : Derivation R D M), (∀ x ∈ J, ∀ n : ℕ, δ (e.dpow (n+1) x) = e.dpow n x • δ x) →
      δ t = δ.liftKaehlerDifferential (freeFormPull a η - freeFormPull b ω)) :
    KaehlerDifferential.D R D t + freeFormPull b ω - freeFormPull a η ∈ freePDRelations R e := by
  let δ := pdModelDer20 R e
  let q := (freePDRelations R e).mkQ
  have lift (w : Ω[D⁄R]) : δ.liftKaehlerDifferential w = q w := by
    refine kahler_add_ext (δ.liftKaehlerDifferential.restrictScalars R)
      (q.restrictScalars R) ?_ w
    intro x z
    rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
      map_smul,map_smul,δ.liftKaehlerDifferential_comp_D]
    rfl
  have hd := h _ δ (pdModelDer20_gamma e)
  rw [lift,map_sub] at hd
  apply (Submodule.Quotient.mk_eq_zero (freePDRelations R e)).mp
  change q (KaehlerDifferential.D R D t + freeFormPull b ω - freeFormPull a η) = 0
  rw [map_sub,map_add,sub_eq_zero]
  exact eq_sub_iff_add_eq.mp hd

#print axioms pdModelDer20_gamma
#print axioms pdModelQuot20
end Q484.CrystalFull
