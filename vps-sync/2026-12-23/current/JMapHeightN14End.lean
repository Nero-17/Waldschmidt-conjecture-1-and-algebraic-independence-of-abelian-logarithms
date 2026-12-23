import Q484.Mixed.Endomorphism
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
noncomputable section
variable {K : Type} [Field K] (A : AbelianVariety K) (T : Type)
    (f : productScheme A T ⟶ productScheme A T)

def n14_action (L : Type) [Field L] [Algebra K L] (x : productPoints A T L) :=
  (productSchemePoints A T L).symm (productSchemePoints A T L x ≫ f)

private theorem n14_components (g : ProductEnd A T) :
      ∀ (L : Type) [Field L] [Algebra K L] (x : productPoints A T L),
        productSchemePoints A T L x ≫ g.morphism ≫ Limits.prod.fst = (g.blocks.eval x).1.toMul ∧
        productSchemePoints A T L x ≫ g.morphism ≫ Limits.prod.snd =
          schemeTorusPoints K L T (g.blocks.eval x).2.toMul ∧
        ∀ h : ProductEnd A T, h.morphism = g.morphism → h.points L x = g.blocks.eval x := by
  intro L _ _ x
  rw [g.blocks_eval]
  refine ⟨g.fst L x,g.snd L x,?_⟩
  intro h he
  apply (productSchemePoints A T L).injective
  rw [← h.eval,← g.eval,he]

private def n14Additive {D : Type} [AddCommGroup D] (a : D → D)
    (ha : ∀ x y : D, a (x+y) = a x + a y) : D →+ D where
  toFun := a
  map_add' := ha
  map_zero' := by
    have h := ha 0 0
    rw [zero_add] at h
    exact (add_left_cancel ((add_zero (a 0)).trans h)).symm

private theorem n14Build
    (add : ∀ (L : Type) [Field L] [Algebra K L] (x y : productPoints A T L),
      n14_action A T f L (x + y) = n14_action A T f L x + n14_action A T f L y) :
    ∃ g : ProductEnd A T, g.morphism = f := by
  let points : ∀ (L : Type) [Field L] [Algebra K L],
      productPoints A T L →+ productPoints A T L :=
    fun L _ _ => n14Additive (n14_action A T f L) (add L)
  have he : ∀ (L : Type) [Field L] [Algebra K L] (x : productPoints A T L),
      productSchemePoints A T L x ≫ f = productSchemePoints A T L (points L x) := by
    intro L _ _ x
    exact ((productSchemePoints A T L).apply_symm_apply
      (productSchemePoints A T L x ≫ f)).symm
  exact ⟨⟨f,points,he⟩,rfl⟩

theorem n14_product_end
    (add : ∀ (L : Type) [Field L] [Algebra K L] (x y : productPoints A T L),
      n14_action A T f L (x + y) = n14_action A T f L x + n14_action A T f L y) :
    ∃ g : ProductEnd A T, g.morphism = f ∧
      ∀ (L : Type) [Field L] [Algebra K L] (x : productPoints A T L),
        productSchemePoints A T L x ≫ f ≫ Limits.prod.fst = (g.blocks.eval x).1.toMul ∧
        productSchemePoints A T L x ≫ f ≫ Limits.prod.snd =
          schemeTorusPoints K L T (g.blocks.eval x).2.toMul ∧
        ∀ h : ProductEnd A T, h.morphism = f → h.points L x = g.blocks.eval x := by
  obtain ⟨g,hg⟩ := n14Build A T f add
  refine ⟨g,hg,?_⟩
  rw [← hg]
  exact n14_components A T g

#print axioms n14_product_end
end
end Q484.Mixed
