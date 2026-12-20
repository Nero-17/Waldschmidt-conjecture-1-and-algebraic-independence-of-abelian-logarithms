import Q484.HeightFull.VectorNonSplit
import Q484.HeightFull.VectorSplitAdd

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem vectorCechNonzero {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (univ : E.universal) (d : Fin E.degree)
    (hc : ∀ x : Γ((A.variety ⨯ A.variety).left, ⊤),
      ∃ k : K, x = baseConstant (A.variety ⨯ A.variety) k)
    {U V W : Over (Spec (.of K))} {a : W ⟶ U} {b : W ⟶ V}
    {p : U ⟶ A.variety} {q : V ⟶ A.variety}
    (sq : IsPushout a b p q) (s : schemePoints E.total U) (t : schemePoints E.total V)
    (hs : s.toMul ≫ E.projection = p) (ht : t.toMul ≫ E.projection = q)
    (v : Fin E.degree → Γ(U.left, ⊤)) (w : Fin E.degree → Γ(V.left, ⊤)) :
    restrictPoints E.total a s - restrictPoints E.total b t ≠
      E.kernel W (fun j => a.left.appTop (v j) - b.left.appTop (w j)) := by
  intro eq
  have e : a ≫ (s - E.kernel U v).toMul = b ≫ (t - E.kernel V w).toMul := by
    apply Additive.ofMul.injective
    change restrictPoints E.total a (s - E.kernel U v) =
      restrictPoints E.total b (t - E.kernel V w)
    rw [map_sub,map_sub,E.natural,E.natural]
    rw [show (fun j => a.left.appTop (v j) - b.left.appTop (w j)) =
      (fun j => a.left.appTop (v j)) - (fun j => b.left.appTop (w j)) from rfl,map_sub] at eq
    exact sub_eq_sub_comm.mp eq
  have pr {T : Over (Spec (.of K))} (x : schemePoints E.total T)
      (y : Fin E.degree → Γ(T.left, ⊤)) :
      (x - E.kernel T y).toMul ≫ E.projection = x.toMul ≫ E.projection := by
    apply Additive.ofMul.injective
    change E.project T (x - E.kernel T y) = E.project T x
    rw [map_sub,show E.project T (E.kernel T y) = 0 from
      (E.exactness T _).mpr ⟨y,rfl⟩,sub_zero]
  let f := sq.desc _ _ e
  have hf : f ≫ E.projection = 𝟙 A.variety := by
    apply sq.hom_ext
    · rw [← Category.assoc,Category.comp_id]
      unfold f
      rw [sq.inl_desc,pr,hs]
    · rw [← Category.assoc,Category.comp_id]
      unfold f
      rw [sq.inr_desc,pr,ht]
  obtain ⟨g,hg,hg'⟩ := vectorSplitAddOfConstant E f hf hc
  exact vectorNonSplit E univ d g hg'

#print axioms vectorCechNonzero
end Q484.HeightFull
