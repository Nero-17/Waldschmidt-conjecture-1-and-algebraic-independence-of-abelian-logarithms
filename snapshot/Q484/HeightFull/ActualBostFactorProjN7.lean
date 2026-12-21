import Q484.HeightFull.ActualBostFactorRelN7

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
  {A : AbelianVariety K} [CharZero K] [IsAlgClosed L]
  {U : VectorExtension (actualBostGeomBaseN7 A L)} {E F : VectorExtension A}
  (p : ActualBostTestArrowN7 U E) (q : ActualBostTestArrowN7 U F)
  (a : Fin F.degree → L) (hd : E.degree = 1)

theorem actualBostFactorProjN7 {T : Over (Spec (.of K))}
    {s : T ⟶ Over.mk (fieldSpecMap K L)} {x : T ⟶ E.total} {y : T ⟶ F.total}
    (h : actualBostFactorRelN7 p q a hd s x y) :
    x ≫ E.projection = y ≫ F.projection := by
  obtain ⟨u,w,hx,hy⟩ := h
  have project (G : VectorExtension A) (z t : T ⟶ G.total)
      (v : Fin G.degree → Γ(T.left,⊤))
      (hz : Additive.ofMul z = Additive.ofMul t + G.kernel T v) :
      z ≫ G.projection = t ≫ G.projection := by
    change (Additive.ofMul z).toMul ≫ G.projection = _
    rw [hz, G.additive, (G.exactness T (G.kernel T v)).mpr ⟨v,rfl⟩, add_zero]
    rfl
  rw [project E x (p.app s u) w hx, project F y (q.app s u) _ hy, p.proj, q.proj]

#print axioms actualBostFactorProjN7
end Q484.HeightFull
