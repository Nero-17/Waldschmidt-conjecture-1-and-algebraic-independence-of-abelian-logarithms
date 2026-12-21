import Q484.HeightFull.DescendFiberEdge
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.HeightFull
open Q484.Height Q484.Height.IntegralTorus Q484.Geometry Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem descendEdgeRestrict {R K J I : Type} [CommRing R] [Field K] [Algebra R K]
    {G B W P F : Over (Spec (.of K))} [GrpObj G] (π : G ⟶ B)
    (c : schemeTorus K J ⟶ G) (U : I → B.left.Opens)
    (sec : ∀ i, (U i).toScheme ⟶ G.left) (i j : I)
    (s t : F ⟶ G) (w : P ⟶ F) (q : P ⟶ schemeTorus K J)
    (a : P.left ⟶ P.left) (ha : a ≫ P.hom = P.hom)
    (hw : a ≫ w.left = w.left)
    (he : a ≫ ((w ≫ s) * (q ≫ c)).left = ((w ≫ t) * (q ≫ c)).left)
    (hst : s ≫ π = t ≫ π)
    (hs : ∃ l : F.left ⟶ (U j).toScheme, l ≫ (U j).ι = (s ≫ π).left ∧ s.left = l ≫ sec j)
    (ht : ∃ l : F.left ⟶ (U i).toScheme, l ≫ (U i).ι = (t ≫ π).left ∧ t.left = l ≫ sec i)
    (g : W ⟶ P) (base : W ⟶ B) (hb : g ≫ w ≫ s ≫ π = base) :
    let z := Spec.map (CommRingCat.ofHom (torusScalar R K J))
    descendFiberEdge c U sec base i j (g.left ≫ q.left ≫ z) (g.left ≫ a ≫ q.left ≫ z) := by
  intro z
  obtain ⟨l,hl,hsl⟩ := hs
  obtain ⟨m,hm,htm⟩ := ht
  let d : P ⟶ P := Over.homMk a ha
  have hd : d ≫ w = w := Over.OverMorphism.ext hw
  have e : d ≫ ((w ≫ s) * (q ≫ c)) = (w ≫ t) * (q ≫ c) := Over.OverMorphism.ext he
  rw [MonObj.comp_mul,← Category.assoc,hd] at e
  refine ⟨g.left ≫ w.left ≫ m,g.left ≫ w.left ≫ l,g ≫ w ≫ t,g ≫ w ≫ s,
    g ≫ q,g ≫ d ≫ q,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Category.assoc,Category.assoc,hm,← hst]
    exact congrArg (fun f : W ⟶ B => f.left) hb
  · rw [Category.assoc,Category.assoc,hl]
    exact congrArg (fun f : W ⟶ B => f.left) hb
  · simp only [Over.comp_left,Category.assoc,htm]
  · simp only [Over.comp_left,Category.assoc,hsl]
  · simp only [Over.comp_left,Category.assoc,z]
  · simp only [Over.comp_left,Category.assoc,z,d,Over.homMk_left]
  · have e' := congrArg (fun f : P ⟶ G => g ≫ f) e
    simpa only [MonObj.comp_mul,Category.assoc] using e'

#print axioms descendEdgeRestrict
end Q484.HeightFull
