import Q484.Curve25.SaturationMilne

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Module
open Q484.Main Q484.Spectral Q484.Tensor Q484.OneEquation
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000

theorem milneComplement25 {F : Type} [Field F] (milne : milneAddition25 F) :
    ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left := by
  intro P X i hi hcl
  obtain ⟨C,W,q,t,hq,ht,h,k',hk,het⟩ := milne P X i hcl
  let j := BinaryFan.IsLimit.lift h (𝟙 X.variety) (1 : X.variety ⟶ C.variety)
  have jq : j ≫ q = 𝟙 X.variety := BinaryFan.IsLimit.lift_fst h _ _
  have jt : j ≫ t = 1 := BinaryFan.IsLimit.lift_snd h _ _
  refine ⟨W,j,q,(q ≫ i) * (t ≫ k'),hq,?_,jq,?_,het⟩
  · apply isMonHom_of_additive
    intro T x y
    change (x.toMul * y.toMul) ≫ ((q ≫ i) * (t ≫ k')) =
      (x.toMul ≫ ((q ≫ i) * (t ≫ k'))) * (y.toMul ≫ ((q ≫ i) * (t ≫ k')))
    rw [MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul,
      MonObj.mul_comp, MonObj.mul_comp]
    ac_rfl
  · rw [MonObj.comp_mul, ← Category.assoc, jq, Category.id_comp,
      ← Category.assoc, jt, MonObj.one_comp, mul_one]

end Q484.Curve

