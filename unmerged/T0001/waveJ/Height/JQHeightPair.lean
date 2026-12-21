import JLHeightGraph
import Q484.HeightSilvermanGeometric

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.AddChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

/-- Inversion evaluated on each generalized point. -/
theorem inversionByIdentity {X : Over (Spec (CommRingCat.of K))} (x : X ⟶ A.variety) :
    x ≫ (𝟙 A.variety)⁻¹ = x⁻¹ := by
  change x ≫ (𝟙 A.variety ≫ _) = x ≫ _
  rw [Category.id_comp]

theorem inversionByIdentity_involutive :
    ((𝟙 A.variety)⁻¹).left ≫ ((𝟙 A.variety)⁻¹).left = 𝟙 A.variety.left := by
  have h := (inversionByIdentity A ((𝟙 A.variety)⁻¹)).trans (inv_inv (𝟙 A.variety))
  exact congrArg (fun f : A.variety ⟶ A.variety => f.left) h

/-- Q484_Heights_Frobenius.tex, line 918. The graph step in the symmetric
very ample embedding. The supplied closed immersion s is the next Segre step.
The numerical class calculation for multiplication is separate. -/
theorem abelianSymmetricPair {P T : Scheme} (p : P ⟶ Spec (CommRingCat.of K))
    [IsSeparated p] (e : A.variety.left ⟶ P) [IsClosedImmersion e]
    (base : e ≫ p = A.variety.hom)
    (s : pullback p p ⟶ T) [IsClosedImmersion s] :
    ∃ g : A.variety.left ⟶ pullback p p,
      IsClosedImmersion g ∧ IsClosedImmersion (g ≫ s) ∧
      g ≫ pullback.fst p p = e ∧
      ((𝟙 A.variety)⁻¹).left ≫ g = g ≫ pullback.lift (pullback.snd p p)
        (pullback.fst p p) (pullback.condition (f := p) (g := p)).symm ∧
      ∀ z : A.pointsOver (AlgebraicClosure K),
        z.toMul.left ≫ g ≫ pullback.fst p p = z.toMul.left ≫ e ∧
        z.toMul.left ≫ g ≫ pullback.snd p p = (-z).toMul.left ≫ e := by
  have overBase : ((𝟙 A.variety)⁻¹).left ≫ e ≫ p = e ≫ p := by
    rw [base]
    exact Over.w _
  obtain ⟨g,closed,fst,snd,swap⟩ := closedSymmetricPair p e
    ((𝟙 A.variety)⁻¹).left overBase (inversionByIdentity_involutive A) s
  letI : IsClosedImmersion (g ≫ pullback.fst p p) := by rw [fst]; infer_instance
  refine ⟨g, IsClosedImmersion.of_comp g (pullback.fst p p), closed, fst, swap, ?_⟩
  intro z
  have hz : z.toMul.left ≫ ((𝟙 A.variety)⁻¹).left = (-z).toMul.left :=
    congrArg (fun f => Over.Hom.left f) (inversionByIdentity A z.toMul)
  constructor
  · rw [fst]
  · rw [snd, ← Category.assoc, hz]

end Q484.AddChange
