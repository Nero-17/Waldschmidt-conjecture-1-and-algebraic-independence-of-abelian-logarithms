import Q484.SignedFull.DirectPsiShiftDegree
import Q484.Readout.FlowMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth Q484.Readout MvPolynomial
noncomputable section
variable {I J F V : Type} [Field F]
set_option maxHeartbeats 800000

private theorem mulMass {P Q : MvPolynomial V ℂ} {a b : ℝ}
    (hp : simplexMass P ≤ a) (hq : simplexMass Q ≤ b) :
    simplexMass (P*Q) ≤ a*b :=
  (simplexMass_mul _ _).trans (mul_le_mul hp hq (simplexMass_nonneg _) ((simplexMass_nonneg _).trans hp))

private theorem dzMass (φ : F →+* ℂ) (g₂ : F) (i : I)
    (P : MvPolynomial (ChosenGenerator I J) F) :
    simplexMass (MvPolynomial.map φ (directPsiDz g₂ i P)) ≤
      (8 + ‖φ (g₂/2)‖) * (P.totalDegree * simplexMass (MvPolynomial.map φ P)) := by
  let x : ChosenGenerator I J := directPsiAxis i 1
  have h6 : simplexMass (6 : MvPolynomial (ChosenGenerator I J) ℂ) ≤ 6 := by
    have h := simplexMass_C (ι:=ChosenGenerator I J) (6 : ℂ)
    norm_num at h
    exact h
  have h : simplexMass (6 * (X x * X x) - C (φ (g₂/2))) ≤ 6 + ‖φ (g₂/2)‖ := by
    refine (simplexMass_sub _ _).trans (add_le_add ?_ (simplexMass_C _))
    simpa using mulMass h6 (mulMass (simplexMass_X x) (simplexMass_X x))
  simp only [directPsiDz,Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,map_add,
    map_sub,map_mul,map_ofNat,map_X,map_C]
  refine (simplexMass_add _ _).trans ((add_le_add ((simplexMass_add _ _).trans
    (add_le_add (mulMass (simplexMass_X _) (flowMass_partial φ _ P))
      (mulMass (simplexMass_X _) (flowMass_partial φ _ P))))
    (mulMass h (flowMass_partial φ _ P))).trans ?_)
  apply le_of_eq
  ring

theorem directPsiDeriv_mass (φ : F →+* ℂ) (g₂ : F) (i : I) (r : Fin 3) (h : ℕ) :
    simplexMass (MvPolynomial.map φ (directPsiDeriv (J:=J) g₂ i r h)) ≤
      (8 + ‖φ (g₂/2)‖)^h * h.factorial := by
  induction h with
  | zero => simpa [directPsiDeriv] using simplexMass_X (directPsiAxis (J:=J) i r)
  | succ h ih =>
    rw [show directPsiDeriv (J:=J) g₂ i r (h+1) = directPsiDz g₂ i
      (directPsiDeriv g₂ i r h) from Function.iterate_succ_apply' _ _ _]
    refine (dzMass φ g₂ i _).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (Nat.cast_le.mpr (directPsiDeriv_degree g₂ i r h)) ih
        (simplexMass_nonneg _) (by positivity)) (by positivity)).trans ?_)
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    apply le_of_eq
    ring

#print axioms directPsiDeriv_mass
end
end Q484.Signed.Direct
