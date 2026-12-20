import Q484.HeightProductFormula

namespace Q484.AddChange
variable {F I J : Type*} [Field F] [NumberField F] [Fintype I] [Fintype J]

theorem logHeight_product_pivots (x : I → F) (y : J → F)
    (a : I) (b : J) (hx : x a ≠ 0) (hy : y b ≠ 0) :
    Height.logHeight (fun p : I × J => x p.1 * y p.2) =
      Height.logHeight x + Height.logHeight y := by
  have nx : x ≠ 0 := fun h => hx (congrFun h a)
  have ny : y ≠ 0 := fun h => hy (congrFun h b)
  exact Height.logHeight_fun_mul_eq nx ny

theorem affineHeight_product_pivots (x : I → F) (y : J → F)
    (a : I) (b : J) (hx : x a = 1) (hy : y b = 1) :
    affineHeight (fun p : I × J => x p.1 * y p.2) =
      affineHeight x + affineHeight y := by
  have hp : x a * y b = 1 := by rw [hx, hy, one_mul]
  rw [affineHeight_eq_of_one_coord (fun p : I × J => x p.1 * y p.2) (a,b) hp,
      affineHeight_eq_of_one_coord x a hx, affineHeight_eq_of_one_coord y b hy,
      logHeight_product_pivots x y a b (by rw [hx]; exact one_ne_zero)
        (by rw [hy]; exact one_ne_zero), add_div]

#print axioms affineHeight_product_pivots
end Q484.AddChange
