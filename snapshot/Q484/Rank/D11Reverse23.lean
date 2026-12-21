import Q484.Geometry.Milne

namespace Q484.Rank
open Q484.Geometry CategoryTheory
open scoped CategoryTheory.MonObj

theorem d11Reverse23 (W P : AbelianVariety ℚ) (a : W.variety ⟶ P.variety)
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

#print axioms d11Reverse23
end Q484.Rank
