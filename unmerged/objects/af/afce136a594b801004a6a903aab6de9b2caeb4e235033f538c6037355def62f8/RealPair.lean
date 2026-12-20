import JoinC
import Q484.Crystal.ExceptionFourWitness

namespace Q484.NeroC
open Q484.Crystal Module
open scoped Matrix
noncomputable section
variable {K R D T : Type} [Field K] [Nonempty R]

def quartic (K : Type) [Field K] : Matrix (Fin 5) (Fin 5) K :=
  (exceptionFourMatrix (exceptionFourUpper K) (exceptionFourLower K)).transpose

theorem liftQuartic (A : R → D → Matrix (Fin 5) (Fin 5) K)
    (slot : R × Fin (finrank K (LinearMap.ker (block (quartic K) (quartic K)))) ↪ T) :
    ∃ (x : R → D → Fin 5 × Fin 5 → K) (u : R → T → Fin 5 × Fin 5 → K),
      (∀ a d, block (quartic K) (quartic K) (x a d) = fun ij => A a d ij.1 ij.2) ∧
      (∀ a t, block (quartic K) (quartic K) (u a t) = 0) ∧
      LinearMap.ker (block (quartic K) (quartic K)) ≤
        Submodule.span K (Set.range fun z : R × T => u z.1 z.2) := by
  let P := quartic K
  have hd : P.det ≠ 0 := by
    unfold P quartic
    rw [Matrix.det_transpose]
    exact (exceptionFourWitness K).2
  have hinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hd)
  have lift (v : Fin 5 → K) : ∃ x, P.mulVec x = v := by
    refine ⟨(P⁻¹).mulVec v, ?_⟩
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  exact applyFamily P P A (fun a d j => lift (fun i => A a d i j))
    (fun a d i => lift (fun j => A a d i j)) slot

#print axioms liftQuartic
end
end Q484.NeroC
