import Q484.JointCrystal.ManyPairJetClear
import Q484.JointCrystal.ManyPairSymbolicSplit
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
      simp [manyVariableFrame,Matrix.mul_apply,Fin.sum_univ_two] <;>
      repeat' first | apply gridIdealClear.add | apply mul | apply gridIdealClear.one | apply vx
  simp only [streamDirectionSymbol,Matrix.map_apply,Matrix.submatrix_apply,manyVariableJet,
    leftFamily,Matrix.of_apply]
  split <;> cases (h i).1 <;> simp [Matrix.one_apply,apply_ite,gridIdealClear.zero,frame] <;>
    split <;> first | apply gridIdealClear.one | apply gridIdealClear.zero

theorem manyPairSymbolicClear (g₂ : Option ι × Fin 2 → K) {U : Type}
    (q : U → MvPolynomial (Unit × P (fun _ : Option ι × Fin 2 => Empty)) K)
    (pt : Unit → P (fun _ : Option ι × Fin 2 => Empty) → F)
    (J D e : ℕ) (I B H : Ideal (𝓞 F))
    (hd : ∀ u, (q u).totalDegree ≤ D)
    (he : ∀ i j, (manyPairAxes h g₂ i j).totalDegree ≤ e)
    (hq : ∀ u m, IdealClears I (algebraMap K F ((q u).coeff m)))
    (hw : ∀ i j m, IdealClears B (algebraMap K F ((manyPairAxes h g₂ i j).coeff m)))
    (hx : ∀ j, IdealClears H (ratio pt j))
    (u : U) (k : Fin d → ℕ) (hk : (∑ i,k i) ≤ J) :
    gridIdealClear (I * H^D * (B * H^e)^J * factorialIdeal J)
      (manyPairSymbolicJet (denom (fun _ : Option ι × Fin 2 => Empty))
        (manyPairSymbolicW h lift F g₂) q pt u k) := by
  rw [manyPairSymbolicW_eq]
  refine manyPairSymbolicJet_clear _ _ _ _ _ J D e I B H hd ?_ hq ?_ hx
    (manyPairSymbolClear h lift) u k hk
  · intro i j
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro m hm
    apply le_trans _ (he i j)
    apply le_totalDegree
    rw [mem_support_iff,coeff_map] at hm
    exact mem_support_iff.mpr (fun h => hm (by rw [h,map_zero]))
  · intro i j m
    rw [coeff_map]
    exact hw i j m

#print axioms manyPairSymbolClear
#print axioms manyPairSymbolicClear
end Q484.JointCrystal
