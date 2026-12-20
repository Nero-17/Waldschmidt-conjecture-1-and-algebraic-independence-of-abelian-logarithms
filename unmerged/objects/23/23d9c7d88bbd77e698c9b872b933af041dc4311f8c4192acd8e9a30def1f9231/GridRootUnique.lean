import Q484.HeightFull.OrbitCoverCenter
namespace Q484.Height.PointBiextension
variable {A C L : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
    {D : PointBiextension A L} {ι : A →+ C} {u : ℂ →+ C} {Λ η : ℤ × ℤ →+ ℂ}
    (V : D.Coordinates ι u Λ η)

theorem gridRootUnique (b : A) (x y : D.H b) (z w : ℂ)
    (hb : ι b = u w) (hx : ι (D.π b x) = u z)
    (proj : D.π b x = D.π b y) (eq : V.value b x z w = V.value b y z w) :
    x = y := by
  have nz : V.value b x z w ≠ 0 := by
    have e := V.first b x (-x) z (-z) w hb hx (by rw [map_neg,map_neg,hx,map_neg])
    rw [add_neg_cancel,add_neg_cancel,V.origin b w hb] at e
    intro h
    rw [h,zero_mul] at e
    exact one_ne_zero e
  obtain ⟨m,hm⟩ := (D.ker b (y-x)).mp (by rw [map_sub,proj,sub_self])
  have hy : y = x + D.j b m := by rw [hm,add_sub_cancel]
  rw [hy,center_translate V x m hb hx] at eq
  have em : m = 0 := by
    apply Additive.toMul.injective
    apply Units.ext
    apply (algebraMap L ℂ).injective
    change _ = algebraMap L ℂ 1
    rw [map_one]
    exact mul_left_cancel₀ nz (eq.symm.trans (mul_one _).symm)
  rw [hy,em,map_zero,add_zero]

#print axioms gridRootUnique
end Q484.Height.PointBiextension
