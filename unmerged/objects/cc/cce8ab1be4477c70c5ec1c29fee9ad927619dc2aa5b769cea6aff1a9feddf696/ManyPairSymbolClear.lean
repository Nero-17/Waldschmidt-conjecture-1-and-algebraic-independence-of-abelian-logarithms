import Q484.JointCrystal.ManyPairJetClear
import Q484.SingleCrystal.StreamDirectionSymbol
import Q484.HeightFull.ChosenPsiNorm

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Q484.Height.MarkedProjection Q484.HeightGrid
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField
open scoped Classical
set_option maxHeartbeats 2800000
variable {ι V K F : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Q484.CrystalFull.Letter ι) (lift : ι × Fin 5 → V)
  [Field K] [CharZero K] [Field F] [NumberField F] [Algebra K F]

theorem manyPairSymbolClear (i j : Fin d) :
    gridIdealClear 1 (MvPolynomial.map (algebraMap K F) (streamDirectionSymbol h lift K i j)) := by
  have vx (v : V) : gridIdealClear (1 : Ideal (𝓞 F)) (X v) := by
    intro m
    rw [coeff_X]
    split
    · exact fun a _ => ⟨a,mul_one _⟩
    · exact fun _ _ => ⟨0,by simp⟩
  have mul {p q : MvPolynomial V F} (hp : gridIdealClear 1 p) (hq : gridIdealClear 1 q) :
      gridIdealClear 1 (p*q) := by simpa only [one_mul] using hp.mul hq
  have frame (s : ι) (r t : Fin 2) : gridIdealClear 1
      (MvPolynomial.map (algebraMap K F)
        (rename lift (MvPolynomial.map (algebraMap ℚ K) (manyVariableFrame s r t)))) := by
    fin_cases r <;> fin_cases t <;>
      simp [-Ideal.one_eq_top,manyVariableFrame,Matrix.mul_apply,Fin.sum_univ_two] <;>
      repeat' first | apply gridIdealClear.add | apply mul | apply gridIdealClear.one | apply vx
  simp only [streamDirectionSymbol,Matrix.map_apply,Matrix.submatrix_apply,manyVariableJet,
    leftFamily,Matrix.of_apply]
  split <;> cases (h i).1 <;> simp [-Ideal.one_eq_top,Matrix.one_apply,apply_ite,gridIdealClear.zero,frame] <;>
    intros <;> first | apply gridIdealClear.one | apply gridIdealClear.zero

#print axioms manyPairSymbolClear
end Q484.JointCrystal

