import Q484.HeightFull.VectorFiberRank
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
theorem vectorFiberAdjust {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {U V W : Over (Spec (.of K))} (a : W ⟶ U) (b : W ⟶ V)
    {p : U ⟶ A.variety} {q : V ⟶ A.variety}
    (t : schemePoints E.total U) (r : schemePoints E.total V)
    (ht : t.toMul ≫ E.projection = p) (hr : r.toMul ≫ E.projection = q)
    (D : Fin E.degree → Γ(W.left,⊤)) (v : Fin E.degree → Γ(U.left,⊤))
    (g : Fin E.degree → Γ(V.left,⊤)) (c : Fin E.degree → K)
    (hD : restrictPoints E.total a t - restrictPoints E.total b r = E.kernel W D)
    (hc : c ≠ 0) (u : Γ(W.left,⊤))
    (hu : ∀ i, (D i - a.left.appTop (v i) - b.left.appTop (g i)) * u = baseConstant W (c i)) :
    ∃ (d : Fin E.degree) (x : schemePoints E.total U) (y : schemePoints E.total V)
      (z : Fin E.degree → Γ(W.left,⊤)), x.toMul ≫ E.projection = p ∧
      y.toMul ≫ E.projection = q ∧
      restrictPoints E.total a x - restrictPoints E.total b y = E.kernel W z ∧
      vectorFiberRank E c d W z = z := by
  obtain ⟨d,hd⟩ := Function.ne_iff.mp hc
  refine ⟨d,t - E.kernel U v,r + E.kernel V g,
    D - (fun j => a.left.appTop (v j)) - (fun j => b.left.appTop (g j)),?_,?_,?_,
    vectorFiberRankFix E c d hd W _ u hu⟩
  · rw [← ht]
    apply Additive.ofMul.injective
    change E.project U (t - E.kernel U v) = E.project U t
    rw [map_sub,show E.project U (E.kernel U v) = 0 from
      (E.exactness U _).mpr ⟨v,rfl⟩,sub_zero]
  · rw [← hr]
    apply Additive.ofMul.injective
    change E.project V (r + E.kernel V g) = E.project V r
    rw [map_add,show E.project V (E.kernel V g) = 0 from
      (E.exactness V _).mpr ⟨g,rfl⟩,add_zero]
  · rw [map_sub,map_add,E.natural,E.natural,map_sub,map_sub,← hD]
    abel

#print axioms vectorFiberAdjust
end Q484.HeightFull
