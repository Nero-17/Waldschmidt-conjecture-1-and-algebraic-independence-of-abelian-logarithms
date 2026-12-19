import Q484.Rank.D11ProductMaps

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000

theorem d11ProductCone23 (B C W : AbelianVariety ℚ)
    (q : W.variety ⟶ B.variety) (t : W.variety ⟶ C.variety)
    [IsMonHom q] [IsMonHom t] (h : IsLimit (BinaryFan.mk q t)) :
    ∃ (j : B.variety ⟶ W.variety) (r : C.variety ⟶ W.variety),
      j ≫ q = 𝟙 B.variety ∧ j ≫ t = 1 ∧ r ≫ q = 1 ∧ r ≫ t = 𝟙 C.variety ∧
      (q ≫ j) * (t ≫ r) = 𝟙 W.variety := by
  let j : B.variety ⟶ W.variety := BinaryFan.IsLimit.lift h (𝟙 B.variety) (1 : B.variety ⟶ C.variety)
  let r : C.variety ⟶ W.variety := BinaryFan.IsLimit.lift h (1 : C.variety ⟶ B.variety) (𝟙 C.variety)
  have jq : j ≫ q = 𝟙 B.variety := BinaryFan.IsLimit.lift_fst h _ _
  have jt : j ≫ t = 1 := BinaryFan.IsLimit.lift_snd h _ _
  have rq : r ≫ q = 1 := BinaryFan.IsLimit.lift_fst h _ _
  have rt : r ≫ t = 𝟙 C.variety := BinaryFan.IsLimit.lift_snd h _ _
  refine ⟨j,r,jq,jt,rq,rt,?_⟩
  apply BinaryFan.IsLimit.hom_ext h
  · change ((q ≫ j) * (t ≫ r)) ≫ q = 𝟙 W.variety ≫ q
    rw [MonObj.mul_comp, Category.assoc, jq, Category.comp_id, Category.assoc,
      rq, MonObj.comp_one, mul_one, Category.id_comp]
  · change ((q ≫ j) * (t ≫ r)) ≫ t = 𝟙 W.variety ≫ t
    rw [MonObj.mul_comp, Category.assoc, jt, MonObj.comp_one, Category.assoc,
      rt, Category.comp_id, one_mul, Category.id_comp]

theorem d11ProductRestrictions23 (B C W P : AbelianVariety ℚ)
    (q : W.variety ⟶ B.variety) (t : W.variety ⟶ C.variety)
    (j : B.variety ⟶ W.variety) (r : C.variety ⟶ W.variety)
    (split : (q ≫ j) * (t ≫ r) = 𝟙 W.variety)
    (i : B.variety ⟶ P.variety) (k : C.variety ⟶ P.variety)
    (a : W.variety ⟶ P.variety) [IsMonHom a]
    (left : j ≫ a = i) (right : r ≫ a = k) :
    (q ≫ i) * (t ≫ k) = a := by
  have ha := congrArg (fun f : W.variety ⟶ W.variety => f ≫ a) split
  change ((q ≫ j) * (t ≫ r)) ≫ a = 𝟙 W.variety ≫ a at ha
  rw [MonObj.mul_comp, Category.assoc, left, Category.assoc, right, Category.id_comp] at ha
  exact ha

#print axioms d11ProductCone23
#print axioms d11ProductRestrictions23
end Q484.Rank
