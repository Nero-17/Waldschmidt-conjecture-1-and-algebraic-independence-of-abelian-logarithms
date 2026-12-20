import Q484.MixedSlots.ThreeGridManySeriesN6
import Q484.MixedSlots.ThreeGridCoeffN6
namespace Q484.ChartPhysical
open MvPolynomial
set_option maxHeartbeats 1800000
theorem threeGridSpecDegreeN6 {Vars ι K F : Type} [Field K] [Field F] [Algebra K F]
    (x : Vars → ℤ) (q : MvPolynomial (Vars ⊕ (ι × Fin 3)) K) :
    (threeGridManySpecializeN6 F x q).totalDegree ≤ q.totalDegree := by
  classical
  let t : Vars ⊕ (ι × Fin 3) → MvPolynomial (ι × Fin 3) F :=
    Sum.elim (fun a => C (x a : F)) X
  have ht (i) : (t i).totalDegree ≤ 1 := by
    cases i with
    | inl a => exact (totalDegree_C (x a : F)).le.trans (Nat.zero_le _)
    | inr a => simp [t]
  let f : K →+* MvPolynomial (ι × Fin 3) F := C.comp (algebraMap K F)
  change (eval₂Hom f t q).totalDegree ≤ _
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro i hi
  rw [eval₂Hom_monomial]
  refine (totalDegree_mul ..).trans ?_
  simp only [f,RingHom.comp_apply,totalDegree_C,zero_add]
  refine le_trans ?_ (le_totalDegree hi)
  unfold Finsupp.prod Finsupp.sum
  refine (totalDegree_finsetProd ..).trans (Finset.sum_le_sum ?_)
  intro j _
  exact (totalDegree_pow ..).trans ((Nat.mul_le_mul_left _ (ht j)).trans_eq (mul_one _))
#print axioms threeGridSpecDegreeN6
end Q484.ChartPhysical


