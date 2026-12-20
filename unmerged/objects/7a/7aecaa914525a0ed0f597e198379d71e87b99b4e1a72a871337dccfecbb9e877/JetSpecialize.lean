import Mathlib

namespace Q484.CrystalFull
open MvPolynomial
noncomputable section

variable {ι F : Type*} [Field F]

def jetSpecializeVars (w : F) : ((ι × Fin 3) ⊕ Bool) → MvPolynomial (ι × Fin 3) F
  | .inl i => X i
  | .inr false => 0
  | .inr true => C w

def jetSpecialize (w : F) :
    MvPolynomial ((ι × Fin 3) ⊕ Bool) F →ₐ[F] MvPolynomial (ι × Fin 3) F :=
  aeval (jetSpecializeVars w)

theorem jetSpecialize_aeval {R : Type*} [CommRing R] [Algebra F R]
    (w : F) (P : MvPolynomial ((ι × Fin 3) ⊕ Bool) F) (z : ι × Fin 3 → R) :
    aeval z (jetSpecialize w P) =
      aeval (Sum.elim z (fun b : Bool => if b then algebraMap F R w else 0)) P := by
  have h : (aeval z).comp (jetSpecialize (ι := ι) w) =
      aeval (Sum.elim z (fun b : Bool => if b then algebraMap F R w else 0)) := by
    ext i
    rcases i with i | b
    · simp [jetSpecialize,jetSpecializeVars]
    cases b <;> simp [jetSpecialize,jetSpecializeVars]
  exact DFunLike.congr_fun h P

theorem jetSpecialize_degree (w : F) (P : MvPolynomial ((ι × Fin 3) ⊕ Bool) F) :
    (jetSpecialize w P).totalDegree ≤ P.totalDegree := by
  classical
  have hv (i : (ι × Fin 3) ⊕ Bool) : (jetSpecializeVars w i).totalDegree ≤ 1 := by
    rcases i with i | b
    · simp [jetSpecializeVars]
    cases b <;> simp [jetSpecializeVars]
  unfold jetSpecialize
  conv_lhs => rw [P.as_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  change (C (P.coeff d) : MvPolynomial (ι × Fin 3) F).totalDegree +
    (∏ i ∈ d.support, jetSpecializeVars w i ^ d i).totalDegree ≤ _
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
    (show (∑ i ∈ d.support, d i) ≤ P.totalDegree from le_totalDegree hd))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hv i))

end
end Q484.CrystalFull

