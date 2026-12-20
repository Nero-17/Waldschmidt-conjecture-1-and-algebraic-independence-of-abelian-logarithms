import Q484.Katz.Entry77GridBasisColumn
namespace Q484.Katz
open Q484.Height Q484.JointCrystal Q484.Height.ComplexFactor Q484.Mixed Q484.Height.MarkedProjection
open Q484.CrystalFull Q484.Crystal Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem entry77GridDividedOne {N : ℕ} [NeZero N] (V : Frame ℂ) (Λ : ℤ × ℤ →+ ℂ)
    (ha : Λ (1,0) = 2 * Real.pi * Complex.I * V⁻¹ 1 0)
    (hb : Λ (0,1) = 2 * Real.pi * Complex.I * V⁻¹ 1 1) (t : Fin 2 → ZMod N) :
    entry77GridPairValue V 1 t = (N : ℚ)⁻¹ • Λ ((t 0).val,(t 1).val) := by
  have eq : (((t 0).val : ℤ),((t 1).val : ℤ)) =
      (t 0).val • ((1,0) : ℤ × ℤ) + (t 1).val • ((0,1) : ℤ × ℤ) := by
    ext <;> simp [nsmul_eq_mul]
  rw [eq,map_add,map_nsmul,map_nsmul,ha,hb,Rat.smul_def,entry77GridPairValue,Fin.sum_univ_two]
  simp only [nsmul_eq_mul,Rat.cast_inv,Rat.cast_natCast]
  ring

#print axioms entry77GridDividedOne
end Q484.Katz
