import Q484.HeightFull.PicIdealRep
import Q484.HeightFull.PicIdealReducedChord
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddChange
open Q484.Main Q484.Curve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]

variable {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : A.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

include rep in
theorem picIdealActualChord
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (T : Over (Spec (.of K))) [LocallyOfFiniteType T.hom] [IsReduced T.left]
    (f g : T ⟶ vectorOpen A (e ⁻¹ᵁ U K 2))
    (r : T ⟶ vectorOpen A (e ⁻¹ᵁ U K 1))
    (add : r ≫ vectorOpenMap A _ = (f ≫ vectorOpenMap A _) * (g ≫ vectorOpenMap A _)) :
    let x := f.left.appTop (picIdealRatio e 2 0)
    let y := f.left.appTop (picIdealRatio e 2 1)
    let a := g.left.appTop (picIdealRatio e 2 0)
    let b := g.left.appTop (picIdealRatio e 2 1)
    let s := -(r.left.appTop (picIdealRatio e 1 0))
    let z := r.left.appTop (picIdealRatio e 1 2)
    (1+b*z)*(x-a) = (s+a*z)*(y-b) := by
  apply picIdealReducedChord T W h₁ h₂ h₃
  intro p
  let X : A.pointsOver ℂ := Additive.ofMul ((p ≫ f) ≫ vectorOpenMap A _)
  let Y : A.pointsOver ℂ := Additive.ofMul ((p ≫ g) ≫ vectorOpenMap A _)
  have sum : (p ≫ r) ≫ vectorOpenMap A _ = (X + Y).toMul := by
    simp only [Category.assoc,add,MonObj.comp_mul]
    rfl
  obtain ⟨P,hP,nP,cP⟩ := picIdealRep e u rep 2 (p ≫ f) X rfl
  obtain ⟨Q,hQ,nQ,cQ⟩ := picIdealRep e u rep 2 (p ≫ g) Y rfl
  obtain ⟨R,hR,nR,cR⟩ := picIdealRep e u rep 1 (p ≫ r) (X+Y) sum
  refine ⟨P,Q,R,?_,nP,nQ,nR,cP 0,cP 1,cQ 0,cQ 1,?_,(cR 2).symm⟩
  · rw [hR,hP,hQ,map_add]
  · rw [map_neg]
    exact congrArg Neg.neg (cR 0).symm

#print axioms picIdealActualChord
end Q484.HeightFull
