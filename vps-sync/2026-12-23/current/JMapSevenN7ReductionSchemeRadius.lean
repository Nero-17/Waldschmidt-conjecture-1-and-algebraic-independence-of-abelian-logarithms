import JMapSevenN7ReductionQuotientRadius
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open CategoryTheory AlgebraicGeometry Q484.Main Q484.Geometry
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {R : Type} [CommRing R]

def N7SchemeLift {O B : Type} [CommRing O] [CommRing B] [Algebra O R]
    (J : Ideal R) (f : R →+* B) (u : O →+* B) : Prop :=
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  let x := Spec.map (CommRingCat.ofHom f)
  let z := Spec.map (CommRingCat.ofHom u)
  let q := Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp (algebraMap O R)))
  ∃! y : Spec (.of B) ⟶ Spec (.of (R ⧸ J)), y ≫ i = x ∧ y ≫ q = z

theorem n7SpecQuotientOver {O B : Type} [CommRing O] [CommRing B] [Algebra O R]
    (J : Ideal R) (f : R →+* B) (u : O →+* B) (hf : f.comp (algebraMap O R) = u) :
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    let x := Spec.map (CommRingCat.ofHom f)
    let z := Spec.map (CommRingCat.ofHom u)
    let r := Spec.map (CommRingCat.ofHom (algebraMap O R))
    let q := Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp (algebraMap O R)))
    IsClosedImmersion i ∧ i ≫ r = q ∧ x ≫ r = z ∧
      (N7SchemeLift J f u ↔ ∃! g : R ⧸ J →+* B, g.comp (Ideal.Quotient.mk J) = f) := by
  intro i x z r q
  haveI ci : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of R) J
  have hi : i ≫ r = q := by
    unfold i r q
    rw [← Spec.map_comp] <;> rfl
  have hx : x ≫ r = z := by
    unfold x r z
    rw [← Spec.map_comp, ← hf] <;> rfl
  refine ⟨ci,hi,hx,?_⟩
  change (∃! y : Spec (.of B) ⟶ Spec (.of (R ⧸ J)), y ≫ i = x ∧ y ≫ q = z) ↔ _
  constructor
  · rintro ⟨y,⟨hy,_⟩,_⟩
    have eq : CommRingCat.ofHom (Ideal.Quotient.mk J) ≫ Spec.preimage y =
        CommRingCat.ofHom f := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage]
      exact hy
    have hg : (Spec.preimage y).hom.comp (Ideal.Quotient.mk J) = f :=
      congrArg CommRingCat.Hom.hom eq
    refine ⟨(Spec.preimage y).hom,hg,?_⟩
    intro g h
    apply RingHom.ext
    intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun (h.trans hg.symm) b
  · rintro ⟨g,hg,_⟩
    let y := Spec.map (CommRingCat.ofHom g)
    have hy : y ≫ i = x := by
      unfold y i x
      rw [← Spec.map_comp, ← hg] <;> rfl
    refine ⟨y,⟨hy,?_⟩,?_⟩
    · rw [← hi, ← Category.assoc, hy, hx]
    · intro y' h
      exact (cancel_mono i).mp (h.1.trans hy.symm)

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]

theorem n7ReductionSchemeIff (M : IntermediateField ℚ_[p] L) [Algebra (n7_integer_ring M) R]
    (F : R →+* valuationSubring p L)
    (hF : F.comp (algebraMap (n7_integer_ring M) R) = n7_integer_map M)
    (J : Ideal R) (hJ : J.FG) (ε : ℝ) (hε : 0 < ε) :
    let D := Q484.Local.reductionIdeal (valuationSubring p L) (fun a => a.property)
      (local_norm p L).2.1 ε hε
    let Fε := (Ideal.Quotient.mk D).comp F
    let u := (Ideal.Quotient.mk D).comp (n7_integer_map M)
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
    let r := Spec.map (CommRingCat.ofHom (algebraMap (n7_integer_ring M) R))
    IsClosedImmersion i ∧
    i ≫ r = Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk J).comp
      (algebraMap (n7_integer_ring M) R))) ∧
    Spec.map (CommRingCat.ofHom Fε) ≫ r = Spec.map (CommRingCat.ofHom u) ∧
    (N7SchemeLift J Fε u ↔ ∃! g : R ⧸ J →+* (↥(valuationSubring p L) ⧸ D),
      g.comp (Ideal.Quotient.mk J) = Fε) ∧
    (N7SchemeLift J Fε u ↔ n7_reduction_sup F J < ε) := by
  intro D Fε u i r
  have he : Fε.comp (algebraMap (n7_integer_ring M) R) = u :=
    congrArg (fun g => (Ideal.Quotient.mk D).comp g) hF
  obtain ⟨ci,hi,hx,eq⟩ := n7SpecQuotientOver J Fε u he
  obtain ⟨factor,strict⟩ := n7ReductionQuotientIff F J hJ ε hε
  exact ⟨ci,hi,hx,eq,eq.trans (factor.trans strict)⟩

theorem n7ReductionSchemeRadius (M : IntermediateField ℚ_[p] L) [Algebra (n7_integer_ring M) R]
    (F : R →+* valuationSubring p L)
    (hF : F.comp (algebraMap (n7_integer_ring M) R) = n7_integer_map M)
    (J : Ideal R) (hJ : J.FG) :
    sInf (insert (1 : ℝ) {ε : ℝ | ∃ hε : 0 < ε, ε ≤ 1 ∧
      let D := Q484.Local.reductionIdeal (valuationSubring p L) (fun a => a.property)
        (local_norm p L).2.1 ε hε
      N7SchemeLift J ((Ideal.Quotient.mk D).comp F)
        ((Ideal.Quotient.mk D).comp (n7_integer_map M))}) = n7_reduction_sup F J := by
  rw [← n7ReductionQuotientRadius F J hJ]
  apply congrArg (sInf : Set ℝ → ℝ)
  apply congrArg (insert (1 : ℝ) : Set ℝ → Set ℝ)
  ext ε
  simp only [Set.mem_setOf_eq]
  apply exists_congr
  intro hp
  exact and_congr_right fun _ => (n7ReductionSchemeIff M F hF J hJ ε hp).2.2.2.1

#print axioms n7SpecQuotientOver
#print axioms n7ReductionSchemeIff
#print axioms n7ReductionSchemeRadius
end
end Q484.PackSeven
