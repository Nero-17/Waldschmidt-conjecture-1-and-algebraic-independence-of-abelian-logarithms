import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open CategoryTheory Opposite AlgebraicGeometry
namespace Q484.Projection.N7AffineQuotient
noncomputable section
universe u
variable (X : Scheme.{u}) [IsAffine X] (J : Ideal Γ(X, ⊤))
set_option backward.isDefEq.respectTransparency false

def immersion : Spec (.of (Γ(X, ⊤) ⧸ J)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ X.isoSpec.inv

instance closed : IsClosedImmersion (immersion X J) := by
  unfold immersion
  infer_instance

theorem globalMap : (immersion X J).appTop =
    CommRingCat.ofHom (Ideal.Quotient.mk J) ≫
      (Scheme.ΓSpecIso (.of (Γ(X, ⊤) ⧸ J))).inv := by
  have hi : X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso Γ(X, ⊤)).hom, Iso.inv_hom_id,
      ← Scheme.toSpecΓ_appTop, ← Scheme.Hom.comp_appTop]
    change (X.isoSpec.hom ≫ X.isoSpec.inv).appTop = _
    rw [Iso.hom_inv_id, Scheme.Hom.id_appTop]
  rw [immersion, Scheme.Hom.comp_appTop, hi]
  exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Ideal.Quotient.mk J))).symm

theorem definingIdeal : RingHom.ker (immersion X J).appTop.hom = J := by
  rw [globalMap]
  let e := Scheme.ΓSpecIso (.of (Γ(X, ⊤) ⧸ J))
  ext x
  rw [RingHom.mem_ker]
  change e.inv (Ideal.Quotient.mk J x) = 0 ↔ x ∈ J
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro h
    have h' := congrArg (fun z => e.hom z) h
    simpa only [Iso.inv_hom_id_apply, map_zero] using h'
  · intro h
    rw [h, map_zero]

theorem uniqueFactor (S : Scheme.{u}) (f : S ⟶ X) :
    (∃! g : S ⟶ Spec (.of (Γ(X, ⊤) ⧸ J)), g ≫ immersion X J = f) ↔
      J ≤ RingHom.ker f.appTop.hom := by
  constructor
  · rintro ⟨g,rfl,_⟩
    rw [Scheme.Hom.comp_appTop]
    intro x hx
    have h : (immersion X J).appTop.hom x = 0 := by
      rw [← RingHom.mem_ker, definingIdeal]
      exact hx
    rw [RingHom.mem_ker]
    change g.appTop.hom ((immersion X J).appTop.hom x) = 0
    rw [h, map_zero]
  · intro h
    let φ : CommRingCat.of (Γ(X, ⊤) ⧸ J) ⟶ Γ(S, ⊤) :=
      CommRingCat.ofHom (Ideal.Quotient.lift J f.appTop.hom (fun x hx => h hx))
    let g : S ⟶ Spec (.of (Γ(X, ⊤) ⧸ J)) :=
      (ΓSpec.adjunction.homEquiv S (op (CommRingCat.of (Γ(X, ⊤) ⧸ J)))) φ.op
    have hg : g ≫ immersion X J = f := by
      apply ext_of_isAffine
      rw [Scheme.Hom.comp_appTop, globalMap, Category.assoc,
        ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ]
      ext x
      exact Ideal.Quotient.lift_mk J f.appTop.hom (fun a ha => h ha)
    exact ⟨g,hg,fun g' hg' => (cancel_mono (immersion X J)).mp (hg'.trans hg.symm)⟩

#print axioms closed
#print axioms globalMap
#print axioms definingIdeal
#print axioms uniqueFactor
end
end Q484.Projection.N7AffineQuotient
