import Q484.Rank.D11ProductCone23

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000

/-- The first restriction identifies the given subvariety. The complementary
map is obtained by restricting the same addition morphism. -/
theorem d11ProductDataCone23 (P : AbelianVariety ℚ)
    (milne : ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left →
      ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
        (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
        (h : IsLimit (BinaryFan.mk q t))
        (a : W.variety ⟶ P.variety) (u : P.variety ⟶ W.variety)
        (_ha : IsMonHom a) (_hu : IsMonHom u) (n : ℕ), 0 < n ∧
        BinaryFan.IsLimit.lift h (𝟙 B.variety) (1 : B.variety ⟶ C.variety) ≫ a = i ∧
        a ≫ u = W.multiplication n) :
    d11ProductData P := by
  intro B i hi hcl
  obtain ⟨C,W,q,t,hq,ht,h,a,u,ha,hu,n,hn,left,inv⟩ := milne B i hcl
  obtain ⟨j,r,jq,jt,rq,rt,split⟩ := d11ProductCone23 B C W q t h
  have hj : j = BinaryFan.IsLimit.lift h (𝟙 B.variety) (1 : B.variety ⟶ C.variety) := by
    apply BinaryFan.IsLimit.hom_ext h
    · exact jq.trans (BinaryFan.IsLimit.lift_fst h _ _).symm
    · exact jt.trans (BinaryFan.IsLimit.lift_snd h _ _).symm
  have hr : IsMonHom r := by
    apply isMonHom_of_additive
    intro T x y
    apply BinaryFan.IsLimit.hom_ext h
    · change ((x.toMul * y.toMul) ≫ r) ≫ q =
        ((x.toMul ≫ r) * (y.toMul ≫ r)) ≫ q
      rw [Category.assoc, rq, MonObj.comp_one, MonObj.mul_comp]
      simp only [Category.assoc, rq, MonObj.comp_one, one_mul]
    · change ((x.toMul * y.toMul) ≫ r) ≫ t =
        ((x.toMul ≫ r) * (y.toMul ≫ r)) ≫ t
      rw [Category.assoc, rt, Category.comp_id, MonObj.mul_comp]
      simp only [Category.assoc, rt, Category.comp_id]
  have ja : j ≫ a = i := by rw [hj, left]
  refine ⟨C,W,r ≫ a,q,t,inferInstance,hq,ht,⟨h⟩,u,hu,n,hn,?_⟩
  rw [d11ProductRestrictions23 B C W P q t j r split i (r ≫ a) a ja rfl]
  exact inv

#print axioms d11ProductDataCone23
end Q484.Rank
