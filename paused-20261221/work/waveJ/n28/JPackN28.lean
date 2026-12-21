import JResumeN28Two
import JActualNextHorizontal

namespace Q484.N28

theorem initializedDiskAtTwo_unique {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (hp : ‖(2 : K)‖ < 1)
    (a e u r s t : K) (hint : ∀ i, ‖longCoeff u r s t a i‖ ≤ 1)
    (hunit : ‖longDisc u a‖ = 1)
    (f df g dg : ℕ → K) (hf : LegendreTaylor a f df) (hg : LegendreTaylor a g dg)
    (h0 : f 0 = 1) (h1 : df 0 = e) (h2 : g 0 = 0) (h3 : dg 0 = 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : K, ‖z-a‖ < ρ → z ≠ 0 ∧ z ≠ 1 ∧
      (∀ v ∈ [f,df,g,dg], Summable (fun n : ℕ => v n * (z-a)^n)) ∧
      (∀ i : Fin 5, ‖longCoeff u r s t z i‖ ≤ 1 ∧
        ‖longCoeff u r s t z i - longCoeff u r s t a i‖ < 1) ∧ ‖longDisc u z‖ = 1 := by
  obtain ⟨_,ha,hb⟩ := regularOfUnit hunit
  obtain ⟨y,dy,w,dw,ρ,hy,hw,hinit,hρ,hall⟩ :=
    initializedDiskAtTwo ultra hp a e u r s t hint hunit
  simp only [localFrame, centerValue] at hinit
  have hentry (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) hinit
  have hy0 : y 0 = 1 := hentry 0 0
  have hdy0 : dy 0 = e := hentry 1 0
  have hw0 : w 0 = 0 := hentry 0 1
  have hdw0 : dw 0 = 1 := hentry 1 1
  obtain ⟨rfl,rfl⟩ := legendreTaylor_unique ha hb hf hy (h0.trans hy0.symm) (h1.trans hdy0.symm)
  obtain ⟨rfl,rfl⟩ := legendreTaylor_unique ha hb hg hw (h2.trans hw0.symm) (h3.trans hdw0.symm)
  exact ⟨ρ,hρ,hall⟩

end Q484.N28
