import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.Height.NumberField

namespace Q484.JointCrystal
open Height WeierstrassCurve.Affine
set_option maxHeartbeats 2200000

private theorem linearFourHeight {F J : Type} [Field F] [NumberField F] [Fintype J]
    (A : J × Fin 4 → F) (x : Fin 4 → F) (y : J → F)
    (ha : ∀ j i, A (j,i) ^ 3 = A (j,i))
    (hy : ∀ j, ∑ i, A (j,i) * x i = y j) :
    logHeight y ≤ (Module.finrank ℚ F : ℝ) * Real.log 4 + logHeight x := by
  have h : A ^ 3 = A := funext fun p => ha p.1 p.2
  have hh := logHeight_pow A 3
  rw [h] at hh
  norm_num at hh
  have hzero : logHeight A = 0 := by linarith
  have hlin := logHeight_linearMap_apply_le A x
  rw [funext hy, NumberField.totalWeight_eq_finrank, hzero, add_zero] at hlin
  simpa [Nat.card_eq_fintype_card] using hlin

private theorem symHeightBounds {F : Type} [Field F] [NumberField F] (a b c d : F) :
    let x := ![a*c,a*d,b*c,b*d]
    let y := ![a*c,a*d+b*c,b*d]
    |logHeight y - logHeight x| ≤ (Real.log 4 + Real.log 3) * Module.finrank ℚ F := by
  intro x y
  let A : Fin 3 × Fin 4 → F :=
    ![![1,0,0,0], ![0,1,1,0], ![0,0,0,1]].uncurry
  have hu := linearFourHeight A x y
    (by intro j i; fin_cases j <;> fin_cases i <;> simp [A])
    (by intro j; fin_cases j <;> simp [A,x,y,Fin.sum_univ_succ])
  let q : Fin 4 × Fin 3 → F :=
    ![![x 0,0,0],![0,x 1,-x 0],![0,x 2,-x 0],![0,0,x 3]].uncurry
  let B : (Fin 4 × Fin 3) × Fin 4 → F :=
    fun p => match p.1 with
      | (0,0) => ![1,0,0,0] p.2
      | (1,1) => ![0,1,0,0] p.2
      | (2,1) => ![0,0,1,0] p.2
      | (1,2) | (2,2) => ![-1,0,0,0] p.2
      | (3,2) => ![0,0,0,1] p.2
      | _ => 0
  have hq := linearFourHeight B x q
    (by rintro ⟨j,k⟩ i; fin_cases j <;> fin_cases k <;> fin_cases i <;> norm_num [B])
    (by rintro ⟨j,k⟩; fin_cases j <;> fin_cases k <;> simp [B,q,Fin.sum_univ_succ])
  have hxy : (fun j => ∑ i, q (j,i) * y i) = x ^ 2 := by
    funext j
    fin_cases j <;> simp [q,x,y,Fin.sum_univ_three] <;> ring
  have hl := logHeight_linearMap_apply_le q y
  rw [hxy,logHeight_pow,NumberField.totalWeight_eq_finrank,Nat.card_eq_fintype_card,
    Fintype.card_fin] at hl
  norm_num only [Nat.cast_ofNat] at hl
  have hp : 0 ≤ (Module.finrank ℚ F : ℝ) * Real.log 3 :=
    mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  apply abs_sub_le_iff.mpr
  constructor <;> linarith

theorem chainSymHeight : ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
    (W : WeierstrassCurve.Affine F) (P Q : W.Point),
    |logHeight (P.sym2x Q) - (P.naiveHeight + Q.naiveHeight)| ≤ C * Module.finrank ℚ F := by
  refine ⟨Real.log 4 + Real.log 3, ?_⟩
  intro F _ _ W P Q
  have hv (v : Fin 2 → F) : ![v 0,v 1] = v := by ext i; fin_cases i <;> simp
  have hn (R : W.Point) : ![R.xRep 0,R.xRep 1] ≠ 0 := by rw [hv]; exact R.xRep_ne_zero
  have h := symHeightBounds (P.xRep 0) (P.xRep 1) (Q.xRep 0) (Q.xRep 1)
  dsimp only at h
  rw [Point.sym2x_eq, Point.naiveHeight_eq_logHeight, Point.naiveHeight_eq_logHeight]
  simp only [logHeight_eq_log_mulHeight] at h ⊢
  rw [← mulHeight_mul_mulHeight (hn P) (hn Q), hv, hv,
    Real.log_mul (mulHeight_pos _).ne' (mulHeight_pos _).ne'] at h
  exact h

#print axioms chainSymHeight
end Q484.JointCrystal
