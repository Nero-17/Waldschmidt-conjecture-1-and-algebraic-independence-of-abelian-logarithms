import Q484.SignedFull.DirectPsiLayerMass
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
private theorem psiMassSingle {A : Type} (φ : F →+* ℂ) (a : MvPolynomial A F) (z : V) (h : ℕ) :
    psiPolyMass φ (C a * X z ^ h) ≤ simplexMass (MvPolynomial.map φ a) := by
  rw [X_pow_eq_monomial,C_mul_monomial,mul_one]
  exact psiPolyMass_monomial φ _ _

theorem directPsiShift_mass (φ : F →+* ℂ) (n₀ : ℕ) (g₂ : F) (i : I) (r : Fin 3) (h : ℕ) :
    psiLayerMass φ (directPsiShift (J:=J) n₀ g₂ i r) h ≤
      ((8 + ‖φ (g₂/2)‖) * n₀ + n₀)^h := by
  let x : MvPolynomial (ChosenGenerator I J) F := C (n₀:F) * X (.inl ())
  have hx : simplexMass (MvPolynomial.map φ x) ≤ (n₀:ℝ) := by
    unfold x
    rw [map_mul,map_X,map_C,map_natCast]
    simpa using mulMass (simplexMass_C (n₀ : ℂ))
      (simplexMass_X (Sum.inl () : ChosenGenerator I J))
  have hm : simplexMass (MvPolynomial.map φ (C ((h.factorial : F)⁻¹) *
      directPsiDeriv (J:=J) g₂ i r h * x^h)) ≤ ((8 + ‖φ (g₂/2)‖) * n₀)^h := by
    rw [map_mul,map_mul,map_C,map_inv₀,map_natCast,map_pow,mul_pow]
    refine mulMass ?_ ((simplexMass_pow _ _).trans
      (pow_le_pow_left₀ (simplexMass_nonneg _) hx h))
    refine (mulMass (simplexMass_C _) (directPsiDeriv_mass φ g₂ i r h)).trans ?_
    rw [norm_inv,Complex.norm_natCast,mul_left_comm,inv_mul_cancel₀ (by positivity),mul_one]
  rw [psiLayerMass,directPsiShift,PowerSeries.coeff_mk]
  refine (psiPolyMass_add φ _ _).trans ((add_le_add
    ((psiMassSingle φ _ _ _).trans hm) le_rfl).trans ?_)
  split
  · next he =>
      rw [he.1,pow_one,pow_one]
      exact add_le_add le_rfl ((by simpa only [pow_one] using
        psiMassSingle φ x (Sum.inl (.inl (i,1)) : MarkParam I J) 1 :
          psiPolyMass φ (C x * X (.inl (.inl (i,1)) : MarkParam I J)) ≤ _).trans hx)
  · rw [show psiPolyMass φ (0 : MvPolynomial (MarkParam I J)
      (MvPolynomial (ChosenGenerator I J) F)) = 0 by simp [psiPolyMass],add_zero]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) h

#print axioms directPsiShift_mass
end
end Q484.Signed.Direct
