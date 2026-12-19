import Q484.Unnumbered.AppBPriceCapN6
import Q484.Unnumbered.AppBTimeFloorN6

namespace Q484.Unnumbered

theorem appBCapFloorN7 (h e K c : ℕ) (large : 2 ≤ h^c) :
    let D := e*h^c / h^K
    let B := e*h^(10*c) / h^K
    let m := e*h^(20*c) / h^K
    D*h^K ≤ e*h^c ∧ B*h^K ≤ e*h^(10*c) ∧
      e*h^(20*c) < (m+1)*h^K ∧ (D+B)*h^c+B ≤ m := by
  intro D B m
  have hh : 1 ≤ h := by
    by_contra! he
    have hz : h = 0 := by omega
    cases c <;> simp [hz] at large
  have hp : 0 < h^K := pow_pos (show 0 < h from hh) _
  have ha : D*h^K ≤ e*h^c := Nat.div_mul_le_self _ _
  have hb : B*h^K ≤ e*h^(10*c) := Nat.div_mul_le_self _ _
  refine ⟨ha,hb,?_,?_⟩
  · by_contra! hn
    have bad : m+1 ≤ m := (Nat.le_div_iff_mul_le hp).mpr hn
    omega
  apply (Nat.le_div_iff_mul_le hp).mpr
  have hd : D*h^K ≤ e*h^(10*c) :=
    ha.trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ hh (by omega)))
  have step : 2*h^c+1 ≤ (h^c)^10 := by
    have h3 : 2*h^c+1 ≤ (h^c)^3 := by
      nlinarith [Nat.mul_le_mul_left (h^c) large, Nat.mul_le_mul_left ((h^c)^2) large]
    exact h3.trans (pow_le_pow_right₀ (by omega) (by decide))
  calc
    ((D+B)*h^c+B)*h^K = (D*h^K+B*h^K)*h^c+B*h^K := by ring
    _ ≤ (e*h^(10*c)+e*h^(10*c))*h^c+e*h^(10*c) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add hd hb)) hb
    _ = e*h^(10*c)*(2*h^c+1) := by ring
    _ ≤ e*h^(10*c)*(h^c)^10 := Nat.mul_le_mul_left _ step
    _ = e*h^(20*c) := by
      rw [← pow_mul,mul_assoc,← pow_add,show 10*c+c*10 = 20*c by omega]

#print axioms appBCapFloorN7
end Q484.Unnumbered
