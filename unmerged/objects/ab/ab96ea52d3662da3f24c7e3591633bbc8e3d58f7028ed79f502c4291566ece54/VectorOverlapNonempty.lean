import Q484.HeightFull.VectorCechNonzero
import Q484.HeightFull.VectorOpenSquare
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false

theorem vectorOverlapNonempty {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (univ : E.universal) (d : Fin E.degree)
    (U V : A.variety.left.Opens) (cover : U ⊔ V = ⊤)
    (t : schemePoints E.total (vectorOpen A U)) (r : schemePoints E.total (vectorOpen A V))
    (ht : t.toMul ≫ E.projection = vectorOpenMap A U)
    (hr : r.toMul ≫ E.projection = vectorOpenMap A V) :
    Nonempty (U ⊓ V : A.variety.left.Opens) := by
  by_contra hempty
  let W := vectorOpen A (U ⊓ V)
  haveI : IsEmpty W.left := not_nonempty_iff.mp hempty
  apply vectorCechNonzero E univ d (vectorOpenSquare A U V cover) t r ht hr 0 0
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  let B := fun _ : Empty => (⊥ : W.left.Opens)
  have hb : iSup B = ⊤ := by
    apply top_unique
    intro x _
    exact isEmptyElim x
  apply (W.left.openCoverOfIsOpenCover B hb).hom_ext
  intro i
  exact Empty.elim i

#print axioms vectorOverlapNonempty
end Q484.HeightFull


