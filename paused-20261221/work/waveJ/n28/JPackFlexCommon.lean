import JPackFlexDisk
import JPackTwoOrdinary
namespace Q484.N28

theorem ordinary_flex_common {K : Type*} [NormedField K] [CharZero K]
    [CompleteSpace K] [IsAlgClosed K]
    (ultra : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hp : ‖(2 : K)‖ < 1) (a e : K)
    (hj : ‖256*(1-a+a^2)^3/(a^2*(a-1)^2)‖ = 1)
    (f df g dg : ℕ → K) (hf : LegendreTaylor a f df) (hg : LegendreTaylor a g dg)
    (h0 : f 0 = 1) (h1 : df 0 = e) (h2 : g 0 = 0) (h3 : dg 0 = 1) :
    ∃ (u r s t U R S : K) (ρ : ℝ), 0 < ρ ∧ ∀ z : K, ‖z-a‖ < ρ →
      z ≠ 0 ∧ z ≠ 1 ∧
      (∀ v ∈ [f,df,g,dg], Summable (fun n : ℕ => v n*(z-a)^n)) ∧
      (∀ i : Fin 5, ‖longCoeff u r s t z i‖ ≤ 1 ∧
        ‖longCoeff u r s t z i-longCoeff u r s t a i‖ < 1) ∧ ‖longDisc u z‖ = 1 ∧
      (∀ i : Fin 5, ‖longCoeff U R S 0 z i‖ ≤ 1 ∧
        ‖longCoeff U R S 0 z i-longCoeff U R S 0 a i‖ < 1) ∧ ‖longDisc U z‖ = 1 := by
  have hd : a^2*(a-1)^2 ≠ 0 := by
    intro h
    rw [h,div_zero,norm_zero] at hj
    exact zero_ne_one hj
  obtain ⟨U,R,S,hOrd⟩ := ordinary_two_initialized ultra hp a _ e hj
    (by rw [mul_assoc,div_mul_cancel₀ _ hd])
  obtain ⟨_,_,_,_,ρ₀,_,_,_,hp₀,ho⟩ := hOrd
  obtain ⟨ha,hb,_,hc,hw⟩ := ho a (by simpa using hp₀)
  obtain ⟨u,r,s,t,_,_,_,_,ρ₁,_,_,_,hp₁,hl⟩ :=
    integral_j_two_initialized ultra hp a e ha hb hj.le
  obtain ⟨_,_,_,hc',hw'⟩ := hl a (by simpa using hp₁)
  obtain ⟨δ,hδ,h₁⟩ := initializedDiskAtTwo_unique ultra hp a e u r s t
    (fun i => (hc' i).1) hw' f df g dg hf hg h0 h1 h2 h3
  obtain ⟨ε,hε,h₂⟩ := initializedDiskAtTwo_unique ultra hp a e U R S 0
    (fun i => (hc i).1) hw f df g dg hf hg h0 h1 h2 h3
  refine ⟨u,r,s,t,U,R,S,min δ ε,lt_min hδ hε,?_⟩
  intro z hz
  obtain ⟨h₀,h₁',hsum,hlong,hdisc⟩ := h₁ z (lt_of_lt_of_le hz (min_le_left _ _))
  exact ⟨h₀,h₁',hsum,hlong,hdisc,(h₂ z (lt_of_lt_of_le hz (min_le_right _ _))).2.2.2⟩

end Q484.N28
