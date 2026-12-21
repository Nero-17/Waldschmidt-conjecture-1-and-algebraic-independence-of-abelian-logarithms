import Q484.HeightFull.DescendTriplePoint
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
variable {R S T D X : Scheme.{0}} (β : S ⟶ R) (z : T ⟶ R) (v : D ⟶ R) (A : T.Opens)

abbrev descendStageX := pullback.fst (A.ι ≫ z) v ≫ A.ι ≫ z
abbrev descendStageR := pullback.snd β (descendStageX z v A) ≫ pullback.fst (A.ι ≫ z) v ≫ A.ι
abbrev descendStageV := pullback.snd β (descendStageX z v A) ≫ pullback.snd (A.ι ≫ z) v

variable (d : pullback β (descendStageX z v A) ⟶ pullback β (descendStageX z v A))
  (χ : X ⟶ S) (r : X ⟶ T)

def descendActionGraph (q y : X ⟶ D) : Prop :=
  ∃ g : X ⟶ pullback β (descendStageX z v A),
    g ≫ pullback.fst β _ = χ ∧ g ≫ descendStageR β z v A = r ∧
    g ≫ descendStageV β z v A = q ∧ g ≫ d ≫ descendStageV β z v A = y

theorem descendActionTotal (hd : d ≫ pullback.fst β _ = pullback.fst β _)
    (hr : r ≫ z = χ ≫ β) (l : X ⟶ A.toScheme) (hl : l ≫ A.ι = r)
    (q : X ⟶ D) (hq : q ≫ v = χ ≫ β) :
    ∃ y, descendActionGraph β z v A d χ r q y ∧ y ≫ v = χ ≫ β := by
  obtain ⟨g,hg,hs,ht⟩ := descendTriplePoint β z v A χ r hr l hl q hq
  refine ⟨g ≫ d ≫ descendStageV β z v A,⟨g,hg,hs,ht,rfl⟩,?_⟩
  have hv : descendStageV β z v A ≫ v = pullback.fst β (descendStageX z v A) ≫ β := by
    unfold descendStageV
    rw [Category.assoc,← pullback.condition]
    exact (pullback.condition (f := β) (g := descendStageX z v A)).symm
  rw [Category.assoc,Category.assoc,hv,← Category.assoc d,hd,← Category.assoc,hg]

#print axioms descendActionTotal
end
end Q484.HeightFull
