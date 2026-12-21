import JPackTwoOrdinary
namespace Q484.N28

theorem ordinary_two_legendre_disk {K : Type*} [NormedField K] [CharZero K]
    [CompleteSpace K] [IsAlgClosed K]
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (a e : K)
    (hj : ‖256 * (1-a+a^2)^3 / (a^2 * (a-1)^2)‖ = 1) :
    ∃ (u r s : K) (f df g dg : ℕ → K) (ρ : ℝ),
      LegendreTaylor a f df ∧ LegendreTaylor a g dg ∧
      localFrame a a f df g dg = !![1,0;e,1] ∧ 0 < ρ ∧
      ∀ z : K, ‖z-a‖ < ρ → z ≠ 0 ∧ z ≠ 1 ∧
        (∀ v ∈ [f,df,g,dg], Summable (fun n : ℕ => v n * (z-a)^n)) ∧
        (∀ i : Fin 5, ‖longCoeff u r s 0 z i‖ ≤ 1 ∧
          ‖longCoeff u r s 0 z i - longCoeff u r s 0 a i‖ < 1) ∧ ‖longDisc u z‖ = 1 := by
  have hd : a^2 * (a-1)^2 ≠ 0 := by
    intro h
    rw [h,div_zero,norm_zero] at hj
    exact zero_ne_one hj
  exact ordinary_two_initialized ultra hp a _ e hj
    (by rw [mul_assoc,div_mul_cancel₀ _ hd])

end Q484.N28
