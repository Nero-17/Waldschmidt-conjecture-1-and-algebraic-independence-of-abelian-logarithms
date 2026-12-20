import Q484.SignedFull.DirectPsiRawPhysical
import Q484.HeightFull.ChosenIdealWord
import Q484.Readout.FlowMass
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid Q484.Smooth Q484.Readout MvPolynomial NumberField
open scoped Classical NumberField
noncomputable section
variable {I J F : Type} [Field F] [NumberField F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (n : ℕ) (g₂ : F) (t : I → F) (row col : J → I) (e : Fin d ≃ Col I J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 500000
theorem rawPsiField_deg (i : Fin d) (j : PsiGenerator I J) :
    (rawPsiField n g₂ t row col e i j).totalDegree ≤ 3 := by
  rcases j with (_ | (⟨a,r⟩ | ⟨j,s⟩)) | j
  · simp [rawPsiField]
  · simp only [rawPsiField]
    fin_cases r
    · refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
      exact (totalDegree_mul _ _).trans (by simp)
    · exact (totalDegree_mul _ _).trans (by simp)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C,add_zero]
      exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp [totalDegree_X_pow])) (by simp))
  · cases s <;> simp only [rawPsiField,Bool.false_eq_true,if_false,if_true,totalDegree_neg] <;>
      refine (totalDegree_mul _ _).trans ?_ <;> rw [totalDegree_X] <;>
      try rw [totalDegree_neg]
    all_goals refine Nat.add_le_add (le_refl 1) (show _ ≤ 2 from ?_) <;>
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_) <;>
      refine (totalDegree_mul _ _).trans ?_ <;> rw [totalDegree_C,add_zero] <;>
      refine (totalDegree_mul _ _).trans ?_ <;> rw [totalDegree_C,add_zero] <;>
      refine (totalDegree_mul _ _).trans ?_ <;> rw [totalDegree_X] <;>
      exact Nat.add_le_add ((totalDegree_sub _ _).trans (show _ ≤ 1 by simp)) le_rfl
  · simp only [rawPsiField]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,add_zero]
    exact (totalDegree_mul _ _).trans (by simp [totalDegree_X_pow])
#print axioms rawPsiField_deg
theorem rawPsiField_clear {D : Ideal (𝓞 F)}
    (h2 : IdealClears D (2:F)⁻¹) (hg : IdealClears D (g₂/2))
    (ht : ∀ i, IdealClears D (t i)) (i : Fin d) (j : PsiGenerator I J) :
    gridIdealClear (D^2) (rawPsiField n g₂ t row col e i j) := by
  let V := PsiGenerator I J
  have int (a : ℤ) : gridIdealClear 1 (C (a:F) : MvPolynomial V F) :=
    gridIdealClear.of_scalar (fun b _ => ⟨b*a,by simp⟩)
  have vel (l : Col I J) : gridIdealClear 1
      (C (chosenPhysicalTangent (n:F) (Pi.single (e i) 1) l) : MvPolynomial V F) := by
    cases l <;> simp [chosenPhysicalTangent,Pi.single_apply] <;> split <;>
      simp [gridIdealClear.one,gridIdealClear.zero] <;> simpa using int (-(n:ℤ))
  have atom (a : V) : gridIdealClear 1 (X a : MvPolynomial V F) := by
    intro m
    rw [coeff_X]
    split
    · exact fun b _ => ⟨b,by simp⟩
    · exact fun b _ => ⟨0,by simp⟩
  have neg {A : Ideal (𝓞 F)} {p : MvPolynomial V F} (h : gridIdealClear A p) :
      gridIdealClear A (-p) := by simpa using (int (-1)).mul h
  have free {p : MvPolynomial V F} (h : gridIdealClear 1 p) (A : Ideal (𝓞 F)) :
      gridIdealClear A p := h.restrict (by simp)
  have mul {p q : MvPolynomial V F} {A : Ideal (𝓞 F)} (h : gridIdealClear A p)
      (h' : gridIdealClear 1 q) : gridIdealClear A (p*q) := by simpa using h.mul h'
  have six : gridIdealClear 1 (C (6:F) : MvPolynomial V F) := by simpa using int 6
  rcases j with (_ | (⟨a,r⟩ | ⟨j,s⟩)) | j
  · exact free (vel _) _
  · fin_cases r
    · exact free ((mul (atom _) (vel _)).add (vel _)) _
    · exact free (mul (atom _) (vel _)) _
    · simp only [rawPsiField,Matrix.cons_val_two,sub_eq_add_neg]
      refine mul ?_ (vel _)
      apply gridIdealClear.add
      · rw [sq (X _ : MvPolynomial V F)]; exact free (mul six (mul (atom _) (atom _))) _
      · exact neg ((gridIdealClear.of_scalar hg).restrict (Ideal.pow_le_pow_right (show 1 ≤ 2 by decide) |>.trans_eq (pow_one D)))
  · simp only [rawPsiField,sub_eq_add_neg]
    rw [mul_comm]
    refine mul ?_ (atom _)
    suffices ∀ a b : Col I J, ∀ l m : V, gridIdealClear (D^2)
        (C (chosenPhysicalTangent (n:F) (Pi.single (e i) 1) a) +
        (X l + -C (t (col j))) * X m * C (2:F)⁻¹ *
        C (chosenPhysicalTangent (n:F) (Pi.single (e i) 1) b)) by
      cases s
      · exact neg (this _ _ _ _)
      · exact this _ _ _ _
    intro a b l m
    rw [sq]
    exact (free (vel _) _).add (mul ((mul ((free (atom _) D).add
      (neg (gridIdealClear.of_scalar (ht _)))) (atom _)).mul (gridIdealClear.of_scalar h2)) (vel _))
  · simp only [rawPsiField,sq (X _ : MvPolynomial V F)]
    exact free (mul (mul (neg (mul (atom _) (atom _))) (atom _)) (vel _)) _
#print axioms rawPsiField_clear

end
end Q484.Signed.Direct
