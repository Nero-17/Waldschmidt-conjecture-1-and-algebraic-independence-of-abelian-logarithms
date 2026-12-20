import Q484.Unnumbered.AppBPinnedN6

namespace Q484.Unnumbered
open Filter
open scoped Classical

/-- D, B and m are the advice, pin and time caps of ATG §15.1.
The cost functions use the same advice on every public selector. -/
structure AppBPriceCapN6 (h e c K D B m d : ℕ)
    (Z F : (Fin (h^2) → Bool) → Matrix (Fin d) (Fin d) ℝ) where
  adviceScale : D * h^K ≤ e * h^c
  pinScale : B * h^K ≤ e * h^(10*c)
  timeScale : e * h^(20*c) < (m+1) * h^K
  large : 2 ≤ h^c
  code : List Bool
  fits : code.length ≤ h^2
  advice : List Bool
  short : advice.length ≤ D
  auxiliary : List Bool → (Fin (h^2) → Bool) → List Bool → ℕ
  work : List Bool → (Fin (h^2) → Bool) → List Bool → ℕ
  copyCost : ℕ
  copying : copyCost * h^2 ≤ B
  uniform : ∀ w (s : List Bool), s.length ≤ m →
    auxiliary advice w s ≤ B ∧ work advice w s ≤ (D+B) * h^c
  P : ControllerPlan (h^2) d
  pairs : ValidPairsN6 P
  execute : ∀ w : Fin (h^2) → Bool, (∀ i, w i = code[i.val]?.getD false) →
    code.length ≤ h^2 → advice.length ≤ D →
    (∀ s : List Bool, s.length ≤ m → auxiliary advice w s ≤ B ∧
      work advice w s + copyCost * h^2 ≤ m) →
    Z w = ∑ j, P.output (controllerCopyN6 w (h^2)) j
  compressed : F (controllerPadN6 code) = pairs.exterior

namespace AppBPriceCapN6
variable {h e c K D B m d : ℕ}
    {Z F : (Fin (h^2) → Bool) → Matrix (Fin d) (Fin d) ℝ}
    (A : AppBPriceCapN6 h e c K D B m d Z F)

include A in
theorem budget : (D+B) * h^c + B ≤ m := by
  have hh : 0 < h := by
    by_contra! hn
    have h0 : h = 0 := Nat.eq_zero_of_le_zero hn
    have hl := A.large
    rw [h0] at hl
    cases c <;> simp at hl
  have hd : D * h^K ≤ e * h^(10*c) :=
    A.adviceScale.trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ hh (by omega)))
  have hl := A.large
  have step : 2 * h^c + 1 ≤ (h^c)^10 := by
    have h3 : 2 * h^c + 1 ≤ (h^c)^3 := by
      nlinarith [Nat.mul_le_mul_left (h^c) hl, Nat.mul_le_mul_left ((h^c)^2) hl]
    exact h3.trans (pow_le_pow_right₀ (by omega) (by decide))
  apply Nat.le_of_lt_succ
  by_contra! hn
  have hbig := Nat.mul_le_mul_right (h^K) hn
  apply (not_le_of_gt A.timeScale)
  refine hbig.trans ?_
  calc
    ((D+B)*h^c+B)*h^K = (D*h^K+B*h^K)*h^c+B*h^K := by ring
    _ ≤ (e*h^(10*c)+e*h^(10*c))*h^c+e*h^(10*c) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add hd A.pinScale)) A.pinScale
    _ = e*h^(10*c)*(2*h^c+1) := by ring
    _ ≤ e*h^(10*c)*(h^c)^10 := Nat.mul_le_mul_left _ step
    _ = e*h^(20*c) := by
      rw [← pow_mul,mul_assoc,← pow_add,show 10*c+c*10 = 20*c by omega]

include A in
theorem run :
    ∃ (code : List Bool) (P : ControllerPlan (h^2) d) (V : ValidPairsN6 P),
      code.length ≤ h^2 ∧
      Z (controllerPadN6 code) = ∑ j, P.output (controllerCopyN6 (controllerPadN6 code) (h^2)) j ∧
      F (controllerPadN6 code) = V.exterior := by
  refine ⟨A.code,A.P,A.pairs,A.fits,A.execute _ (fun _ => rfl) A.fits A.short ?_,A.compressed⟩
  intro s hs
  obtain ⟨ha,hw⟩ := A.uniform (controllerPadN6 A.code) s hs
  exact ⟨ha,(Nat.add_le_add hw A.copying).trans A.budget⟩

end AppBPriceCapN6
#print axioms AppBPriceCapN6.run
end Q484.Unnumbered

