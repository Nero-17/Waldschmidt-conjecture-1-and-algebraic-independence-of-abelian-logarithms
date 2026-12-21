import Q484.HeightFull.ChosenGridMass
import Q484.HeightFull.ChosenIdealJoint

namespace Q484.HeightGrid
open Q484.Smooth Q484.Local Q484.Mixed NumberField MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor
open scoped Classical

theorem entry77TrimMass {F V W S Y : Type} [Field F] [NumberField F] [Fintype V] [Fintype Y]
    (repl : W → S → Matrix Y Y (MvPolynomial V F)) {D : ℕ} {A : ℝ} (ha : 0 ≤ A)
    (hd : ∀ v u i j, (repl v u i j).totalDegree ≤ D)
    (hc : ∀ v (τ : F →+* ℂ) u i j m, ‖τ ((repl v u i j).coeff m)‖ ≤ A)
    (v : W) (σ : F →ₐ[ℚ] ℂ) (u : S) (i : Y) :
    ∑ j, nodeMass σ 1 (repl v u i j) ≤
      (Fintype.card Y:ℝ) * (((D:ℝ)+1)^Fintype.card V * A) := by
  have hentry (j : Y) : nodeMass σ 1 (repl v u i j) ≤ ((D:ℝ)+1)^Fintype.card V * A := by
    have hs : ((repl v u i j).support.card:ℝ) ≤ ((D:ℝ)+1)^Fintype.card V := by
      exact_mod_cast Q484.Quant.supportCardBound _ (hd v u i j)
    refine (nodeMass_le σ 1 le_rfl _ (hd v u i j) (fun m _ => hc v σ.toRingHom u i j m)).trans ?_
    simp only [Nat.cast_one, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_right hs ha
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hentry j)).trans
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

#print axioms entry77TrimMass
end Q484.HeightGrid
