import Q484.HeightFull.AbscissaLift
namespace Q484.HeightFull
open Q484.Height Q484.AddChange WeierstrassCurve.Affine
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve.Affine F}
theorem chainNaiveHeight (P : W.Point) :
    affineHeight (fun _ : Unit => markedX P) = P.naiveHeight / Module.finrank ℚ F := by
  let e : Option Unit ≃ Fin 2 :=
    { toFun := fun i => i.elim 1 (fun _ => 0)
      invFun := fun i => if i = 0 then some () else none
      left_inv := by intro i; cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> decide }
  have eq : (fun i : Option Unit => i.elim (1:F) (fun _ => markedX P)) =
      ![markedX P,1] ∘ e := by funext i; cases i <;> rfl
  unfold affineHeight
  rw [eq,Height.logHeight_comp_equiv,← Height.logHeight₁_eq_logHeight]
  cases P with
  | zero => simp [markedX,Point.naiveHeight,Point.xRep]
  | some x y h => rw [Point.naiveHeight_eq_logHeight₁]; rfl

theorem chainApproxParallelogram [W.IsElliptic] (A B : ℝ)
    (sym : ∀ P Q : W.Point, |Height.logHeight (P.sym2x Q) - (P.naiveHeight + Q.naiveHeight)| ≤ A * Module.finrank ℚ F)
    (add : ∀ x : Fin 3 → F, |Height.logHeight (fun i => (WeierstrassCurve.addSubMap W i).eval x) -
      2 * Height.logHeight x| ≤ B * Module.finrank ℚ F)
    (P Q : W.Point) :
    let h := fun R : W.Point => affineHeight (fun _ : Unit => markedX R)
    |h (P+Q) + h (P-Q) - 2*(h P + h Q)| ≤ 3*A+B := by
  obtain ⟨t,ht₀,ht⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg Height.logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have h₁ := abs_le.mp (sym P Q)
  have h₂ := abs_le.mp (sym (P+Q) (P-Q))
  have h₃ := add (P.sym2x Q)
  rw [← ht,abs_le] at h₃
  dsimp only
  have hr : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=F)
  simp only [chainNaiveHeight,← add_div,← mul_div_assoc,← sub_div,abs_div,abs_of_pos
    hr]
  apply (div_le_iff₀ hr).mpr
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃]
#print axioms chainApproxParallelogram
end Q484.HeightFull
