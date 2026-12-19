import Q484.MixedSlots.ThreeShiftLocalDenN6
namespace Q484.MixedSlots
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 1500000

theorem threeShiftPointDenN6 {F Y X I T : Type} [Field F] [NumberField F]
    [Fintype T] {N D : ℕ} (hn : 0 < N) (z : Y → I × Fin 3 → F)
    (integral : ∀ y i, IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,0)) ∧
      IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,1)) ∧ IsIntegral ℤ (((12*N^4:ℕ):F)*z y (i,2)))
    (coef : X → T → F) (den : Ideal (𝓞 F)) (hne : den ≠ ⊥)
    (clear : ∀ x t, IdealClears den (coef x t))
    (len : X → T → ℕ) (degree : ∀ x t, len x t ≤ D)
    (var : ∀ x t, Fin (len x t) → I × Fin 3) :
    let joint := den * (Ideal.span {((12*N^4:ℕ):𝓞 F)})^D
    let values := fun y x => ∑ t, coef x t * ∏ j, z y (var x t j)
    joint ≠ ⊥ ∧ (∀ y x, IdealClears joint (values y x)) ∧
    ∀ (v : FinitePlace F) y n, maximalDen (values y) ≤ v.maximalIdeal.asIdeal ^ n →
      joint ≤ v.maximalIdeal.asIdeal ^ n := by
  intro joint values
  let P := Ideal.span {((12*N^4:ℕ):𝓞 F)}
  have hP : P ≠ ⊥ := by
    unfold P
    apply mt Ideal.span_singleton_eq_bot.mp
    exact Nat.cast_ne_zero.mpr (by positivity : (12*N^4:ℕ) ≠ 0)
  have point (y : Y) (j : I × Fin 3) : IdealClears P (z y j) := by
    have hi : IsIntegral ℤ (((12*N^4:ℕ):F)*z y j) := by
      rcases j with ⟨i,r⟩
      fin_cases r
      · exact (integral y i).1
      · exact (integral y i).2.1
      · exact (integral y i).2.2
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    let u : 𝓞 F := ⟨_,hi⟩
    refine ⟨b * u,?_⟩
    rw [map_mul, map_mul, map_natCast]
    change _ = algebraMap (𝓞 F) F b * (((12*N^4:ℕ):F)*z y j)
    ring
  have all (y : Y) (x : X) : IdealClears joint (values y x) := by
    apply IdealClears.sum
    intro t _
    exact (clear x t).mul ((idealClearsFinProduct (fun j => z y (var x t j))
      (fun j => point y _)).restrict (Ideal.pow_le_pow_right (degree x t)))
  exact ⟨mul_ne_zero hne (pow_ne_zero D hP), all,
    fun _ y _ h => (le_maximalDen (all y)).trans h⟩

#print axioms threeShiftPointDenN6
end Q484.MixedSlots
