import Q484.HeightFull.ChosenArchMass
import Q484.HeightFull.ChosenArchBits

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
noncomputable section
variable {F V I J X Y : Type} [Field F] [CharZero F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
  [Fintype X] [Fintype Y] [Fintype (F →ₐ[ℚ] ℂ)]

theorem receive_arch_costs (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (s : Finset V) (P : V → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (L b : ℕ) (H C : ℝ)
    (hmass : ∀ v ∈ s, ∀ (σ : F →ₐ[ℚ] ℂ) i j, ∑ w, nodeMass σ 1 (P v i j w) ≤ (2:ℝ)^H)
    (hL : 1 ≤ L)
    (hc : ∀ w, nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w) ≤ (2:ℝ)^C)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good] (t : ℕ)
    {e x y u η loss bad paid : ℝ}
    (he : (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ) ≤ (2:ℝ)^e)
    (hx : (Fintype.card X : ℝ) ≤ (2:ℝ)^x)
    (hy : (Fintype.card Y : ℝ) ≤ (2:ℝ)^y)
    (ht : (t : ℝ) ≤ (2:ℝ)^u) (hη : 0 ≤ η) (hη' : η ≤ (2:ℝ)^(-loss)) :
    let bits := max 0 ((H + (b:ℝ)*Real.logb 2 L) + (C + (fixedDegree row col r f a:ℝ)*Real.logb 2 L))
    e + ((x+y)*t/2 + bits*t) ≤ bad →
    e + ((x+y)*t/2 + (u-loss + (bits+1)*t)) ≤ paid →
    ((Finset.univ.filter (fun σ => ¬ good σ)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (archBudget row col r f a s P L b) ^ t) ≤ (2:ℝ)^bad ∧
    ((Finset.univ.filter good).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (t * η * (archBudget row col r f a s P L b + 1) ^ t)) ≤ (2:ℝ)^paid := by
  intro bits hb hp
  have h := receive_arch_mass row col r f a s P L b H C hmass hL hc
  exact receive_arch_bits good t (archBudget_nonneg row col r f a s P L b)
    (h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)))
    (le_max_left _ _) he hx hy ht hη hη' hb hp

#print axioms receive_arch_costs
end
end Q484.HeightGrid
