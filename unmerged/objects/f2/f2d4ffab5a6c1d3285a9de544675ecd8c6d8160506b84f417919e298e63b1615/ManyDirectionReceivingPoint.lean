import Q484.JointCrystal.ManyDirectionNodeImage
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal MvPolynomial
variable {I E : Type} [Fintype I] [DecidableEq I] [Field E] [CharZero E]

theorem manyVariableEquation_apply (p : MvPolynomial (Empty ⊕ Slots I) ℚ)
    (z : I × Fin 5 → E) :
    aeval z (manyVariableEquation p) =
      aeval (manyEntries Empty.elim (fun s => fiveShears (fun j => z (s,j)))) p := by
  have he : (aeval z : MvPolynomial (I × Fin 5) ℚ →ₐ[ℚ] E).comp
      (aeval (Sum.elim Empty.elim (fun t : Slots I => manyVariableFrame t.1 t.2.1 t.2.2)) :
        MvPolynomial (Empty ⊕ Slots I) ℚ →ₐ[ℚ] MvPolynomial (I × Fin 5) ℚ) =
      aeval (manyEntries Empty.elim (fun s => fiveShears (fun j => z (s,j)))) := by
    ext t
    rcases t with t | ⟨s,i,j⟩
    · exact t.elim
    · fin_cases i <;> fin_cases j <;>
        simp [manyEntries,manyVariableFrame,fiveShears,upperShear,lowerShear,
          Matrix.mul_apply,Fin.sum_univ_two]
  exact DFunLike.congr_fun he p

theorem manyDirectionReceivingPoint (B : I → Frame E) (hb : ∀ i, (B i).det = 1) :
    ∃ z : I × Fin 5 → E, (∀ i, fiveShears (fun j => z (i,j)) = B i) ∧
      ∀ p : MvPolynomial (Empty ⊕ Slots I) ℚ,
        aeval z (manyVariableEquation p) = aeval (manyEntries Empty.elim B) p := by
  choose z hz using fun i => fiveShears_surj (B i) (hb i)
  refine ⟨fun t => z t.1 t.2, hz, ?_⟩
  intro p
  rw [manyVariableEquation_apply]
  exact congrArg (fun A => aeval (manyEntries Empty.elim A) p) (funext hz)

#print axioms manyDirectionReceivingPoint
end Q484.JointCrystal
