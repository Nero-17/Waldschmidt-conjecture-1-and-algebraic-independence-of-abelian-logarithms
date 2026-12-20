import Q484.SignedFull.DirectPsiH
import Q484.Readout.FlowMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Smooth Q484.Readout MvPolynomial
noncomputable section
variable {F : Type} [Field F] [CharZero F] (φ : F →+* ℂ) (g₂ : F)

def psiHKernelBound : ℝ :=
  1 + 6 * ∑ i, simplexMass (MvPolynomial.map φ (psiHZ g₂ 0 i))

theorem one_le_psiHKernelBound : 1 ≤ psiHKernelBound φ g₂ :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => simplexMass_nonneg _))

theorem psiHKernel_mass (k : ℕ) :
    simplexMass (MvPolynomial.map φ (psiHKernel g₂ k)) ≤ (psiHKernelBound φ g₂)^(k+1) := by
  let B := ∑ i, simplexMass (MvPolynomial.map φ (psiHZ g₂ 0 i))
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => simplexMass_nonneg _
  have hm (i) : simplexMass (MvPolynomial.map φ (psiHZ g₂ 0 i)) ≤ B :=
    Finset.single_le_sum (fun j _ => simplexMass_nonneg (MvPolynomial.map φ (psiHZ g₂ 0 j)))
      (Finset.mem_univ i)
  have hw (i : Fin 3) : (psiHZ g₂ 0 i).totalDegree ≤ 2 := by
    fin_cases i
    · change (X 1 : MvPolynomial (Fin 3) F).totalDegree ≤ 2
      simp
    · change (X 2 : MvPolynomial (Fin 3) F).totalDegree ≤ 2
      simp
    · change (6 * (X 1 * X 1) - C (g₂/2) : MvPolynomial (Fin 3) F).totalDegree ≤ 2
      refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (totalDegree_mul _ _).trans ?_
      rw [show (6 : MvPolynomial (Fin 3) F) = C 6 by rw [map_ofNat],totalDegree_C,zero_add]
      exact (totalDegree_mul _ _).trans (by simp)
  have h1 := one_le_psiHKernelBound φ g₂
  have h0 := zero_le_one.trans h1
  have hiter (r : ℕ) :
      let p := (hjetField (psiHZ g₂) 0)^[r] (X 1)
      p.totalDegree ≤ 1+2*r ∧ simplexMass (MvPolynomial.map φ p) ≤
        psiHKernelBound φ g₂ ^ r * r.factorial := by
    induction r with
    | zero => simpa using simplexMass_X (1 : Fin 3)
    | succ r ih =>
      obtain ⟨hd,hs⟩ := ih
      simp only [Function.iterate_succ_apply',hjetField_apply]
      constructor
      · apply totalDegree_finsetSum_le
        intro j _
        exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hw j)
          ((flowDegree_partial _ _).trans hd)).trans (by omega))
      · refine (flowMass_step φ _ hb hm _).trans ?_
        have ht := Nat.cast_le (α := ℝ) |>.mpr hd
        push_cast at ht
        refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (by positivity)) hs
          (simplexMass_nonneg _) (by positivity)).trans ?_
        rw [Nat.factorial_succ,pow_succ',Fintype.card_fin]
        push_cast
        have he : (3:ℝ)*B*(1+2*r) ≤ psiHKernelBound φ g₂ * (r+1) := by
          change (3:ℝ)*B*(1+2*r) ≤ (1+6*B)*(r+1)
          nlinarith [Nat.cast_nonneg (α:=ℝ) r]
        exact (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ psiHKernelBound φ g₂ ^ r *
          (r.factorial : ℝ))).trans_eq (by ring)
  have neg (p : MvPolynomial (Fin 3) ℂ) : simplexMass (-p) = simplexMass p := by
    simp [simplexMass]
  cases k with
  | zero => rw [psiHKernel,map_neg,neg,map_X,pow_one]; exact (simplexMass_X _).trans h1
  | succ k =>
    rw [psiHKernel,map_neg,neg,map_mul,map_C]
    refine (simplexMass_mul _ _).trans ?_
    have hc := simplexMass_C (ι:=Fin 3) (φ (((k+2).factorial : F)⁻¹))
    rw [map_inv₀,map_natCast,norm_inv,Complex.norm_natCast] at hc
    rw [map_inv₀,map_natCast]
    refine (mul_le_mul hc (hiter k).2 (simplexMass_nonneg _) (by positivity)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity : 0 < ((k+2).factorial : ℝ)),mul_comm _ (psiHKernelBound φ g₂ ^ _)]
    exact mul_le_mul (pow_le_pow_right₀ h1 (by omega))
      (Nat.cast_le.mpr (Nat.factorial_le (by omega))) (by positivity) (by positivity)

#print axioms psiHKernel_mass
end
end Q484.Signed.Direct
