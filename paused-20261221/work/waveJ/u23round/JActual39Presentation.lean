import JActual39Atlas
import JActual39GroupCode
import Q484.Spread.AffineScheme
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped Classical CategoryTheory.MonObj
namespace Q484.Rank
open Q484.Geometry Q484.Main
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

def actual39_presented (X : Scheme.{0}) (f : X ⟶ Spec (.of ℚ)) : Prop :=
  ∃ a : CommRingCat.of ℚ ⟶ Γ(X, ⊤),
    (∃ e : X ≅ Spec Γ(X, ⊤), e.hom ≫ Spec.map a = f) ∧
    letI := a.hom.toAlgebra
    ∃ (s : Finset Γ(X, ⊤)) (φ : MvPolynomial ↥s ℚ →ₐ[ℚ] Γ(X, ⊤)),
      Function.Surjective φ ∧
      ∃ r : Finset (MvPolynomial ↥s ℚ),
        Ideal.span (Set.range (fun i : ↥r => actual39_unpack (actual39_pack i.val))) =
          RingHom.ker φ

theorem actual39_present {X : Scheme.{0}} [IsAffine X]
    (f : X ⟶ Spec (.of ℚ)) [LocallyOfFiniteType f] : actual39_presented X f := by
  let a := Spec.preimage (X.isoSpec.inv ≫ f)
  have ha : Spec.map a = X.isoSpec.inv ≫ f := Spec.map_preimage _
  have ht : LocallyOfFiniteType (Spec.map a) := by rw [ha]; infer_instance
  have h : a.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ht
  letI := a.hom.toAlgebra
  letI : Algebra.FiniteType ℚ Γ(X, ⊤) := h
  obtain ⟨s, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (inferInstance : Algebra.FiniteType ℚ Γ(X, ⊤))
  obtain ⟨r, hr⟩ := IsNoetherian.noetherian (RingHom.ker φ)
  refine ⟨a, ⟨X.isoSpec, by rw [ha, Iso.hom_inv_id_assoc]⟩, s, φ, hφ, r, ?_⟩
  have he : Set.range (fun i : ↥r => i.val) = (r : Set (MvPolynomial ↥s ℚ)) := by
    ext p
    constructor
    · rintro ⟨i,rfl⟩
      exact i.property
    · intro hp
      exact ⟨⟨p,hp⟩,rfl⟩
  simp only [actual39_unpack_pack]
  rw [he]
  exact hr

theorem actual39_present_atlas (A : AbelianVariety ℚ) {m : ℕ} (x : Fin m → A.points) :
    ∃ U : Scheme.OpenCover.{0,0} A.variety.left, Finite U.I₀ ∧
      (∀ i, actual39_presented (U.X i) (U.f i ≫ A.variety.hom)) ∧
      (∀ i j, actual39_presented (pullback (U.f i) (U.f j))
        (pullback.fst (U.f i) (U.f j) ≫ U.f i ≫ A.variety.hom)) ∧
      (∀ i k, actual39_graph (x k).toMul.left (U.f i)) ∧
      ∀ (T : Over (Spec (.of ℚ))) [IsAffine T.left]
        (a b : schemePoints A.variety T) (i : U.I₀),
        actual39_graph (a + b).toMul.left (U.f i) ∧
        actual39_graph (-a).toMul.left (U.f i) ∧
        actual39_graph (0 : schemePoints A.variety T).toMul.left (U.f i) := by
  obtain ⟨U,hU,hc,ho,hx,hg⟩ := actual39_atlas A x
  refine ⟨U,hU,?_,?_,hx,hg⟩
  · intro i
    obtain ⟨ha,ht⟩ := hc i
    exact actual39_present _
  · intro i j
    obtain ⟨ha,ht,_⟩ := ho i j
    have := (hc i).2
    exact actual39_present _
end Q484.Rank
