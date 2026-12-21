import JKHeightSegre
namespace Q484.AddChange
variable {F I J : Type} [Field F] (x : I → F) (y : J → F)

theorem segreProductCover (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a b, x a * y b ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hy
  exact ⟨a, b, mul_ne_zero ha hb⟩

theorem segreProductChart (a : I) (b : J) :
    (x a * y b ≠ 0 ↔ x a ≠ 0 ∧ y b ≠ 0) ∧
    (∀ i j, (x i * y j) / (x a * y b) =
      (x i / x a) * (y j / y b)) := by
  constructor
  · exact ⟨fun h => ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩,
      fun h => mul_ne_zero h.1 h.2⟩
  · intro i j
    exact (div_mul_div_comm (x i) (x a) (y j) (y b)).symm

end Q484.AddChange
