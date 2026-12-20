import Q484.Crystal.ExceptionLineChange

namespace Q484.Crystal
open Q484.JointCrystal
variable (k : Type) {K ι κ : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- In Hodge-adapted de Rham bases the pullback is upper triangular.
We only need its invertibility and preservation of the first line. -/
theorem exceptionIsogenyLine
    (A U : ι → M₂) (B V : κ → M₂) (σ : ι ≃ κ)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (C D T : M₂) (hc : C.det ≠ 0) (hd : D.det ≠ 0)
    (ht : T.det ≠ 0) (fil : T 1 0 = 0)
    (hu : ∀ d i j, U d i j ∈ Set.range (algebraMap k K))
    (hv : ∀ d i j, V d i j ∈ Set.range (algebraMap k K))
    (hC : ∀ d, C * A d = U d * C) (hD : ∀ d, D * B d = V d * D)
    (nat : ∀ d, T * A d = B (σ d) * T) :
    cmHodgeLine k C ↔ cmHodgeLine k D := by
  have hdt : (D * T).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hd ht
  have hcomp (d : ι) : (D * T) * A d = V (σ d) * (D * T) := by
    rw [mul_assoc, nat, ← mul_assoc, hD, mul_assoc]
  have h0 : T 0 0 ≠ 0 := by
    intro hz
    apply ht
    simp [Matrix.det_fin_two, fil, hz]
  have col (i : Fin 2) : (D * T) i 0 = D i 0 * T 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, fil]
  refine (exceptionLineChange k A U (fun d => V (σ d)) spanA C (D * T)
    hc hdt hu (fun d => hv (σ d)) hC hcomp).trans ?_
  constructor
  · rintro ⟨c,a,hn,ha⟩
    refine ⟨c / T 0 0,a,div_ne_zero hn h0,?_⟩
    intro i
    apply mul_right_cancel₀ h0
    rw [← col, ha, mul_right_comm (c / T 0 0), div_mul_cancel₀ _ h0]
  · rintro ⟨c,a,hn,ha⟩
    refine ⟨c * T 0 0,a,mul_ne_zero hn h0,?_⟩
    intro i
    rw [col, ha, mul_right_comm]

#print axioms exceptionIsogenyLine
end Q484.Crystal
