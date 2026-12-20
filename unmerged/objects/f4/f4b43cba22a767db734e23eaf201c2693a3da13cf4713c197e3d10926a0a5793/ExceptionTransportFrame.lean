import Q484.Crystal.ExceptionJointBridge

namespace Q484.Crystal
open Q484.JointCrystal
variable {k K α ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- Use one Betti realization of the reference algebra for every target.
The transport X goes from the reference to the target. -/
noncomputable def exceptionTransportFrame
    {M : α → ι → M₂} {s : Finset α} (e : Fin s.card ≃ ↥s)
    (A : ι → M₂) (spanA : Submodule.span K (Set.range A) = ⊤)
    (X : Fin s.card → M₂) (detX : ∀ r, (X r).det = 1)
    (inter : ∀ r d, X r * A d = M (e r) d * X r)
    (pick : Fin (3*s.card) → Fin s.card × Fin 2 × Fin 2)
    (free : AlgebraicIndependent k (fun u => X (pick u).1 (pick u).2.1 (pick u).2.2))
    (C : M₂) (hc : C.det ≠ 0) (U : ι → M₂)
    (hu : ∀ d i j, U d i j ∈ Set.range (algebraMap k K))
    (hcA : ∀ d, C * A d = U d * C) : CMFrame k M s where
  e := e
  A := A
  spanA := spanA
  X := X
  detX := detX
  intertwine := inter
  pick := pick
  free := free
  P := fun r => C * (X r)⁻¹
  hd := by
    intro r
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, detX, Ring.inverse_one, mul_one]
    exact hc
  U := fun _ => U
  ha := fun _ => hu
  he := by
    intro r d
    have h : IsUnit (X r).det := (detX r).symm ▸ isUnit_one
    have h' : (X r)⁻¹ * M (e r) d = A d * (X r)⁻¹ := by
      calc
        _ = (X r)⁻¹ * (M (e r) d * X r) * (X r)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, mul_one]
        _ = _ := by
          rw [← inter, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, one_mul]
    rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc, hcA, Matrix.mul_assoc]

#print axioms exceptionTransportFrame
end Q484.Crystal
