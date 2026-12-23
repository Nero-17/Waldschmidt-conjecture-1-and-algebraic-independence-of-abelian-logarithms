import JMapSevenN6SectionChartMorphism
import JMapSevenN6SectionPullTransition
import Q484.Projection.VeroneseTransition
import Q484.Projection.VeroneseGlue

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart Veronese
noncomputable section
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4096

variable {X : Scheme.{0}} {K I : Type} [Field K]

private theorem n6ReadGluedChart (e : X ⟶ space I K) (j : I) (D : X.Opens)
    (he : e ⁻¹ᵁ U K j = D) (r : I → Γ(X,D))
    (h : ∀ (S : Scheme.{0}) (u : S ⟶ D.toScheme),
      ∃ hu : (u ≫ D.ι ≫ e) ⁻¹ᵁ U K j = ⊤, ∀ k,
        coord (u ≫ D.ι ≫ e) j hu k =
          u.appTop (D.ι.appLE D ⊤ D.ι_preimage_self.ge (r k))) :
    ∀ k, e.appLE (U K j) D he.ge (sectionEquiv K j (ratio K j k)) = r k := by
  have h₀ := h D.toScheme (𝟙 _)
  rw [Category.id_comp] at h₀
  obtain ⟨ht,hval⟩ := h₀
  intro k
  have hc := Scheme.Hom.appLE_comp_appLE D.ι e (U K j) D ⊤ he.ge D.ι_preimage_self.ge
  apply (ConcreteCategory.bijective_of_isIso (D.ι.appLE D ⊤ D.ι_preimage_self.ge)).1
  have value := hval k
  rw [Scheme.Hom.id_appTop] at value
  exact (ConcreteCategory.congr_hom hc (sectionEquiv K j (ratio K j k))).trans value

theorem n6SectionProjectiveGlue (β : X ⟶ Spec (.of K)) (L : X.Modules)
    [Finite I] (t : I → Γ(L,⊤)) :
    let D := fun j => n6SectionStalkOpen L (t j)
    let R := fun j k => (D j).ι.appLE (D j) ⊤ (D j).ι_preimage_self.ge
      (n6SectionRatio L t j k)
    ∃ f : ∀ j, (D j).toScheme ⟶ (U K j).toScheme,
      let m := fun j => f j ≫ (U K j).ι
      (∀ j, m j ≫ projection I K = (D j).ι ≫ β ∧
        (∀ (S : Scheme.{0}) (u : S ⟶ (D j).toScheme),
          ∃ hu : (u ≫ m j) ⁻¹ᵁ U K j = ⊤, ∀ k, coord (u ≫ m j) j hu k = u.appTop (R j k)) ∧
        ∀ k, (m j) ⁻¹ᵁ U K k = (D j).ι ⁻¹ᵁ D k) ∧
      (∀ j k (S : Scheme.{0}) (a : S ⟶ (D j).toScheme) (b : S ⟶ (D k).toScheme),
        a ≫ (D j).ι = b ≫ (D k).ι → a ≫ m j = b ≫ m k) ∧
      (iSup D = ⊤ → ∃ e : X ⟶ space I K,
        (∀ j, (D j).ι ≫ e = m j) ∧
        (∀ g : X ⟶ space I K, (∀ j, (D j).ι ≫ g = m j) → g = e) ∧
        e ≫ projection I K = β ∧
        ∀ j, ∃ he : e ⁻¹ᵁ U K j = D j, ∀ k,
          e.appLE (U K j) (D j) he.ge (sectionEquiv K j (ratio K j k)) =
            n6SectionRatio L t j k) := by
  intro D R
  choose f hf using fun j => n6SectionChartMorphism β L t j
  refine ⟨f,?_⟩
  intro m
  have agree (j k : I) (S : Scheme.{0}) (a : S ⟶ (D j).toScheme)
      (b : S ⟶ (D k).toScheme) (same : a ≫ (D j).ι = b ≫ (D k).ι) :
      a ≫ m j = b ≫ m k := by
    obtain ⟨ha,ca⟩ := (hf j).2.1 S a
    obtain ⟨hb,cb⟩ := (hf k).2.1 S b
    have hj : (b ≫ m k) ⁻¹ᵁ U K j = ⊤ := by
      rw [Scheme.Hom.comp_preimage, (hf k).2.2 j, ← Scheme.Hom.comp_preimage,
        ← same, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self, Scheme.Hom.preimage_top]
    refine coord_ext _ _ j ha hj ?_ ?_
    · have base (i : I) (u : S ⟶ (D i).toScheme) :
          (u ≫ m i) ≫ projection I K = (u ≫ (D i).ι) ≫ β := by
        calc
          (u ≫ m i) ≫ projection I K = u ≫ (m i ≫ projection I K) :=
            Category.assoc u (m i) (projection I K)
          _ = u ≫ ((D i).ι ≫ β) := congrArg (fun g => u ≫ g) (hf i).1
          _ = (u ≫ (D i).ι) ≫ β := (Category.assoc u (D i).ι β).symm
      exact (base j a).trans ((congrArg (fun g => g ≫ β) same).trans (base k b).symm)
    intro l
    obtain ⟨mul,inv,_⟩ := n6SectionPullTransition L t j k S a b same
    have tr := coord_transition (b ≫ m k) k j hb hj l
    rw [cb j,cb l] at tr
    rw [ca l, ← mul l, ← tr, ← mul_assoc, inv, one_mul]
  refine ⟨hf,agree,?_⟩
  intro cover
  obtain ⟨e,he⟩ := Veronese.glue D cover m agree
  refine ⟨e,he,fun g hg => Veronese.hom_ext D cover g e
    (fun j => (hg j).trans (he j).symm),?_,?_⟩
  · apply Veronese.hom_ext D cover
    intro j
    rw [← Category.assoc, he]
    exact (hf j).1
  intro j
  have pre : e ⁻¹ᵁ U K j = D j := by
    symm
    apply Veronese.preimage_eq D cover
    intro k
    rw [he]
    exact ((hf k).2.2 j).symm
  refine ⟨pre,n6ReadGluedChart e j (D j) pre (n6SectionRatio L t j) ?_⟩
  intro S u
  rw [he]
  exact (hf j).2.1 S u

#print axioms n6SectionProjectiveGlue
end
end Q484.Projection
