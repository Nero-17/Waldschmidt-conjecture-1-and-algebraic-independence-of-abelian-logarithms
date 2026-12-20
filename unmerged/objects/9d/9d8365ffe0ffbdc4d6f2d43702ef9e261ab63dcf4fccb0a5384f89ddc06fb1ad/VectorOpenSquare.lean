import Q484.Crystal.TwoOpenGlue
import Q484.Geometry.Points
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] (A : AbelianVariety K)
noncomputable section

def vectorOpen (U : A.variety.left.Opens) : Over (Spec (.of K)) :=
  Over.mk (U.ι ≫ A.variety.hom)

def vectorOpenMap (U : A.variety.left.Opens) : vectorOpen A U ⟶ A.variety :=
  Over.homMk U.ι rfl

def vectorOpenLE {W U : A.variety.left.Opens} (h : W ≤ U) :
    vectorOpen A W ⟶ vectorOpen A U :=
  Over.homMk (A.variety.left.homOfLE h) (by
    change _ ≫ U.ι ≫ A.variety.hom = W.ι ≫ A.variety.hom
    rw [← Category.assoc,Scheme.homOfLE_ι])

theorem vectorOpenSquare (U V : A.variety.left.Opens) (cover : U ⊔ V = ⊤) :
    IsPushout (vectorOpenLE A (inf_le_left (a := U) (b := V)))
      (vectorOpenLE A inf_le_right) (vectorOpenMap A U) (vectorOpenMap A V) := by
  let a := vectorOpenLE A (inf_le_left (a := U) (b := V))
  let b := vectorOpenLE A (inf_le_right (a := U) (b := V))
  have w : a ≫ vectorOpenMap A U = b ≫ vectorOpenMap A V := by
    apply Over.OverMorphism.ext
    exact (Scheme.isPullback_opens_inf U V).w
  have h (s : PushoutCocone a b) : ∃! f : A.variety ⟶ s.pt,
      vectorOpenMap A U ≫ f = s.inl ∧ vectorOpenMap A V ≫ f = s.inr := by
    have g := Q484.Crystal.twoOpenGlue U V cover s.inl.left s.inr.left
      (congrArg (fun m => m.left) s.condition)
    obtain ⟨f,⟨hu,hv⟩,uniq⟩ := g
    have hf : f ≫ s.pt.hom = A.variety.hom := by
      have e := Q484.Crystal.twoOpenGlue U V cover (U.ι ≫ A.variety.hom)
        (V.ι ≫ A.variety.hom) (by rw [← Category.assoc,← Category.assoc,
          Scheme.homOfLE_ι,Scheme.homOfLE_ι])
      apply e.unique _ (show U.ι ≫ A.variety.hom = _ ∧ V.ι ≫ A.variety.hom = _ from ⟨rfl,rfl⟩)
      constructor
      · rw [← Category.assoc,hu]
        exact Over.w s.inl
      · rw [← Category.assoc,hv]
        exact Over.w s.inr
    refine ⟨Over.homMk f hf,⟨Over.OverMorphism.ext hu,Over.OverMorphism.ext hv⟩,?_⟩
    intro m hm
    apply Over.OverMorphism.ext
    exact uniq m.left ⟨congrArg (fun z => z.left) hm.1,congrArg (fun z => z.left) hm.2⟩
  let d := fun s => (h s).exists.choose
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w d
    (fun s => (h s).exists.choose_spec.1) (fun s => (h s).exists.choose_spec.2)
    (fun s m hm hn => (h s).unique ⟨hm,hn⟩ (h s).exists.choose_spec))

#print axioms vectorOpenSquare
end
end Q484.HeightFull
