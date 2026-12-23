import JMapSevenN6SectionFiniteProjection
import JMapSevenN6LinearFormSectionOpen
import JMapSevenN6SectionRatioDescent
import JMapSevenN6ProjectionRatioTransport

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart Veronese
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
open scoped Classical

private theorem n6FrameBack {Y : Scheme.{0}} (L : Y.Modules)
    (l h : Γ(L,⊤)) {W D : Y.Opens} (hd : W = D)
    (r : Γ(Y,W)) (a : Γ(Y,D)) (he : n6NoneTransport hd r = a)
    (act : a • n6SectionValue L l D = n6SectionValue L h D) :
    r • n6SectionValue L l W = n6SectionValue L h W := by
  subst D
  have ra : r = a := he
  rw [ra]
  exact act

theorem n6ProjectionSectionFrames {K I : Type} [Field K] [Infinite K] [Fintype I] (g : ℕ)
    (X₀ : Over (Spec (.of K))) [TopologicalSpace.NoetherianSpace X₀.left]
    [IrreducibleSpace X₀.left] [AlgebraicGeometry.IsReduced X₀.left]
    (proper : IsProper X₀.hom) (dim : topologicalKrullDim X₀.left = g)
    (L : X₀.left.Modules) (t : I → Γ(L,⊤))
    (gen : ∀ x : X₀.left, ∃ W : X₀.left.Opens, x ∈ W ∧ ∃ h : Γ(L,⊤),
      W ≤ n6SectionStalkOpen L h ∧ n6SectionValue L h W ∈
        Submodule.span Γ(X₀.left,W) (Set.range (fun j => n6SectionValue L (t j) W)))
    (aff : ∀ j, IsAffineOpen (n6SectionStalkOpen L (t j)))
    (surj : ∀ j, n6SectionAevalSurjective X₀
      (n6SectionStalkOpen L (t j)) (n6SectionRatio L t j))
    (i : I) (hi : t i ≠ 0) :
    ∃ e : X₀.left ⟶ space I K, IsClosedImmersion e ∧ e ≫ projection I K = X₀.hom ∧
    (∀ j, ∃ hd : e ⁻¹ᵁ U K j = n6SectionStalkOpen L (t j), ∀ k,
      e.appLE (U K j) (n6SectionStalkOpen L (t j)) hd.ge
        (sectionEquiv K j (ratio K j k)) = n6SectionRatio L t j k) ∧
    ∃ v : Option (Fin g) → MvPolynomial I K, ∃ hv : ∀ j, v j ∈ grading I K 1,
    ∃ (π : X₀.left ⟶ space (Option (Fin g)) K) (l : Option (Fin g) → Γ(L,⊤)),
      let W := fun j => π ⁻¹ᵁ U K j
      v none = X i ∧
      (∀ j, l j = n6LinearSection X₀ L t (fun k => (v j).coeff (Finsupp.single k 1))) ∧
      l none = t i ∧ π ≫ projection _ K = X₀.hom ∧ IsFinite π ∧ IsDominant π ∧
      AlgebraicGeometry.IsReduced (space (Option (Fin g)) K) ∧
      (∀ j, W j = e ⁻¹ᵁ Proj.basicOpen (grading I K) (v j)) ∧
      (∀ j, W j = n6SectionStalkOpen L (l j)) ∧
      (∀ j, IsAffineOpen (W j)) ∧ W none = e ⁻¹ᵁ U K i ∧
      W none = n6SectionStalkOpen L (t i) ∧
      (W none : Set X₀.left).Nonempty ∧ Dense (W none : Set X₀.left) ∧
      ∀ j k, π.app (U K j) (sectionEquiv K j (ratio K j k)) •
        n6SectionValue L (l j) (W j) = n6SectionValue L (l k) (W j) := by
  obtain ⟨e,closed,base,charts,v,hv,v0,cov,f,π,overK,_,hd,first,hAff,_,_,frames,
    finite,dominant,reduced,initial,dense⟩ :=
    n6SectionFiniteProjection g X₀ proper dim L t gen aff surj i hi
  letI : IsClosedImmersion e := closed
  let l := fun j => n6LinearSection X₀ L t (fun k => (v j).coeff (Finsupp.single k 1))
  have lin := fun j => n6LinearFormSectionOpen X₀ L t e base charts (v j) (hv j)
  have transport := n6ProjectionRatioTransport e v hv π hd frames
  refine ⟨e,closed,base,charts,v,hv,π,l,?_⟩
  intro W
  refine ⟨v0,fun _ => rfl,(lin none).2.2 i v0,overK,finite,dominant,reduced,hd,
    fun j => (hd j).trans (lin j).1,hAff,first,initial,dense.nonempty,dense,?_⟩
  intro j k
  have act := n6SectionRatioDescent e L (v j) (v k) (hv j) (hv k) (l j) (l k) t
    (fun b => ⟨(lin j).2.1 b,(lin k).2.1 b⟩)
  exact n6FrameBack L (l j) (l k) (hd j)
    (π.app (U K j) (sectionEquiv K j (ratio K j k)))
    (n6LocalRatio e (v j) (v k) (hv j) (hv k)) (transport j k).1 act

#print axioms n6ProjectionSectionFrames
end Q484.Projection
