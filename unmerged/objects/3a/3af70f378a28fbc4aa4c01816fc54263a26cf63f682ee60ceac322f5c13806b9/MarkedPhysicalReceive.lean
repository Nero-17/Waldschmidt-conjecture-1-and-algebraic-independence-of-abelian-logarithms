import Q484.HeightFull.MarkedUnitReceive
import Q484.HeightFull.GridPhysicalValues

namespace Q484.HeightFull
open Q484.Height.MarkedProjection Real
open scoped Classical
variable {L F K I : Type} [Field L] [Field F] [Algebra L F] [NormedField K] {J : I → Type}

theorem markedPhysicalReceive (W : WeierstrassCurve.Affine L)
    (m N : ℕ) (Q : I → (W.baseChange F).Point) (P : ∀ i, J i → (W.baseChange F).Point)
    (B : I → F) (c : ∀ i, J i → F) (τ : F →+* K) (i : I) (j : J i)
    (D b H : ℝ)
    (par : ‖τ (gridParameter W (P i j))‖ ≤ exp H ∧ ‖(τ (gridParameter W (P i j)))⁻¹‖ ≤ exp H)
    (unit : ‖τ (c i j)‖ ≤ exp (66*D)*b^84 ∧ ‖(τ (c i j))⁻¹‖ ≤ exp (66*D)*b^84) :
    ‖τ ((gridPhysical W m N Q P B c).Y i j)‖ ≤ exp (H+66*D)*b^84 ∧
    ‖(τ ((gridPhysical W m N Q P B c).Y i j))⁻¹‖ ≤ exp (H+66*D)*b^84 := by
  simp only [gridPhysical,map_mul,mul_inv,norm_mul,exp_add,mul_assoc]
  exact ⟨mul_le_mul par.1 unit.1 (norm_nonneg _) (exp_pos _).le,
    mul_le_mul par.2 unit.2 (norm_nonneg _) (exp_pos _).le⟩

#print axioms markedPhysicalReceive
end Q484.HeightFull
