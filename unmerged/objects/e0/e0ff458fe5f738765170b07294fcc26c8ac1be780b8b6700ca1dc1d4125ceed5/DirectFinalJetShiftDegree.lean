import Q484.SignedFull.DirectFinalJetTranslation
import Q484.SignedFull.DirectTransportIntegral

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Readout NumberField MvPolynomial
variable {I J S F : Type} [Field F] {L : ℕ}

theorem finalJetTranslate_degree (P : MvPolynomial (FinalParam I J S) F) :
    (finalJetTranslate L P).totalDegree ≤ P.totalDegree := by
  classical
  let Z := fun i : FinalParam I J S => X i + (finalJetOffset L i : MvPolynomial (FinalParam I J S) F)
  change (aeval Z P).totalDegree ≤ P.totalDegree
  have hv (i : FinalParam I J S) : (Z i).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · rw [← map_natCast (C : F →+* MvPolynomial (FinalParam I J S) F), totalDegree_C]
      exact Nat.zero_le _
  conv_lhs => rw [P.as_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (P.coeff d) : MvPolynomial (FinalParam I J S) F).totalDegree +
    (∏ i ∈ d.support, Z i ^ d i).totalDegree ≤ _
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
    (show (∑ i ∈ d.support, d i) ≤ P.totalDegree from le_totalDegree hd))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i))

theorem finalJetTranslate_integral [NumberField F] {D : Ideal (𝓞 F)}
    {P : MvPolynomial (FinalParam I J S) F} (hp : gridIdealClear D P) :
    gridIdealClear D (finalJetTranslate L P) := by
  refine integral_substitution (fun i : FinalParam I J S =>
    X i + (finalJetOffset L i : MvPolynomial (FinalParam I J S) F)) ?_ hp
  intro i m a _
  refine ⟨a * (X i + (finalJetOffset L i : MvPolynomial (FinalParam I J S) (𝓞 F))).coeff m, ?_⟩
  rw [map_mul, ← coeff_map, map_add, map_X, map_natCast]

#print axioms finalJetTranslate_degree
#print axioms finalJetTranslate_integral
end Q484.Signed.Direct
