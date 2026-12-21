import Q484.Rank.D11ProductDataCone23

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000

theorem d11ProductLeft23 (B C W P : AbelianVariety ℚ)
    (q : W.variety ⟶ B.variety) (t : W.variety ⟶ C.variety)
    (h : IsLimit (BinaryFan.mk q t))
    (i : B.variety ⟶ P.variety) (k : C.variety ⟶ P.variety) [IsMonHom k] :
    BinaryFan.IsLimit.lift h (𝟙 B.variety) (1 : B.variety ⟶ C.variety) ≫
      ((q ≫ i) * (t ≫ k)) = i := by
  let j : B.variety ⟶ W.variety :=
    BinaryFan.IsLimit.lift h (𝟙 B.variety) (1 : B.variety ⟶ C.variety)
  have jq : j ≫ q = 𝟙 B.variety := BinaryFan.IsLimit.lift_fst h _ _
  have jt : j ≫ t = 1 := BinaryFan.IsLimit.lift_snd h _ _
  change j ≫ ((q ≫ i) * (t ≫ k)) = i
  rw [MonObj.comp_mul, ← Category.assoc, jq, Category.id_comp,
    ← Category.assoc, jt, MonObj.one_comp, mul_one]

theorem d11ProductFromAddition23 (P : AbelianVariety ℚ)
    (milne : ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left →
      ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
        (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
        (_h : IsLimit (BinaryFan.mk q t))
        (k : C.variety ⟶ P.variety) (_hk : IsMonHom k)
        (u : P.variety ⟶ W.variety) (_hu : IsMonHom u) (n : ℕ), 0 < n ∧
        ((q ≫ i) * (t ≫ k)) ≫ u = W.multiplication n) :
    d11ProductData P := by
  apply d11ProductDataCone23 P
  intro B i hi hcl
  obtain ⟨C,W,q,t,hq,ht,h,k,hk,u,hu,n,hn,inv⟩ := milne B i hcl
  have ha : IsMonHom ((q ≫ i) * (t ≫ k)) := by
    apply isMonHom_of_additive
    intro T x y
    change (x.toMul * y.toMul) ≫ ((q ≫ i) * (t ≫ k)) =
      (x.toMul ≫ ((q ≫ i) * (t ≫ k))) * (y.toMul ≫ ((q ≫ i) * (t ≫ k)))
    rw [MonObj.comp_mul, MonObj.comp_mul, MonObj.comp_mul,
      MonObj.mul_comp, MonObj.mul_comp]
    ac_rfl
  exact ⟨C,W,q,t,hq,ht,h,(q ≫ i) * (t ≫ k),u,ha,hu,n,hn,
    d11ProductLeft23 B C W P q t h i k,inv⟩

#print axioms d11ProductLeft23
#print axioms d11ProductFromAddition23
end Q484.Rank
