import Q484.Geometry.Milne
import Q484.Rank.PolarKernel
namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
variable {K : Type} [Field K]

theorem tower1859Arrow (W P : AbelianVariety K) (a : W.variety ⟶ P.variety)
    [IsMonHom a] [Epi a] (u : P.variety ⟶ W.variety) (n : ℕ)
    (h : a ≫ u = W.multiplication n) :
    u ≫ a = P.multiplication n := by
  apply (cancel_epi a).mp
  rw [← Category.assoc, h]
  let post : schemePoints W.variety W.variety →+
      schemePoints P.variety W.variety :=
    { toFun := fun x => Additive.ofMul (x.toMul ≫ a)
      map_zero' := congrArg Additive.ofMul (MonObj.one_comp a)
      map_add' := fun x y => congrArg Additive.ofMul
        (MonObj.mul_comp x.toMul y.toMul a) }
  have hid : post (Additive.ofMul (𝟙 W.variety)) = Additive.ofMul a :=
    congrArg Additive.ofMul (Category.id_comp a)
  have hm : post ((n : ℤ) • Additive.ofMul (𝟙 W.variety)) =
      (n : ℤ) • Additive.ofMul a := by
    rw [map_zsmul, hid]
  exact (congrArg Additive.toMul hm).trans
    (P.multiplication_apply (n : ℤ) (Additive.ofMul a)).symm

theorem tower1859Points (W P : AbelianVariety K) (a : W.variety ⟶ P.variety)
    [IsMonHom a] [Epi a] (u : P.variety ⟶ W.variety) [IsMonHom u] (n : ℕ)
    (h : a ≫ u = W.multiplication n) :
    (∀ y, mapPoints W P a (mapPoints P W u y) = n • y) ∧
    (∀ x, mapPoints P W u (mapPoints W P a x) = n • x) := by
  constructor
  · intro y
    apply Additive.toMul.injective
    change (y.toMul ≫ u) ≫ a = (n • y).toMul
    rw [Category.assoc, tower1859Arrow W P a u n h, P.multiplication_apply, natCast_zsmul]
  · intro x
    apply Additive.toMul.injective
    change (x.toMul ≫ a) ≫ u = (n • x).toMul
    rw [Category.assoc, h, W.multiplication_apply, natCast_zsmul]

#print axioms tower1859Points
end Q484.Curve
