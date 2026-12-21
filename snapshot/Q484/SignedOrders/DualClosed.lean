import Q484.SignedOrders.DualPT

namespace Q484.Signed

/-- The only characters needed from reverse local Tate duality are the
finite coefficient tests on the Coleman image. -/
theorem signedClosedOfCoefficients {J H : Type*} [AddCommGroup J] [AddCommGroup H]
    {p : ℕ} [Fact p.Prime] [Module (PowerSeries ℤ_[p]) J]
    (tate : J →+ KummerChar H)
    (col : Fin 2 → J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (tests : ∀ i k n, ∃ y : H, ∀ j, tate j y =
      kummerEval p n (PowerSeries.coeff k (col i j))) :
    ∀ i x, (∀ y : H, (∀ z : LinearMap.ker (col i), tate z.val y = 0) →
      tate x y = 0) → col i x = 0 := by
  intro i x hx
  apply PowerSeries.ext
  intro k
  rw [map_zero]
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨y,hy⟩ := tests i k n
  have h := hx y (fun z => by rw [hy, LinearMap.mem_ker.mp z.property, map_zero, map_zero])
  rw [hy] at h
  apply kummerNormalize_injective p n
  rw [map_zero, map_zero]
  exact Subtype.ext h

#print axioms signedClosedOfCoefficients
end Q484.Signed
