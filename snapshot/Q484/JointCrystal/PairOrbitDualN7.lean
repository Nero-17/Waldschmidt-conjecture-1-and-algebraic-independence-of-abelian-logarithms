import Q484.JointCrystal.PairOrbitRootN7

namespace Q484.JointCrystal
open Matrix

theorem pairOrbitDualN7 {d N : ℕ}
    (R : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (c : ℕ)
    (a b : Fin d → ZMod N) :
    ( ((c : ZMod N) • (↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N))ᵀ) *ᵥ a ) ⬝ᵥ
      ((↑R : Matrix (Fin d) (Fin d) (ZMod N)) *ᵥ b) =
      (c : ZMod N) * (a ⬝ᵥ b) := by
  rw [Matrix.smul_mulVec, smul_dotProduct, Matrix.mulVec_transpose,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
    smul_eq_mul]

#print axioms pairOrbitDualN7
end Q484.JointCrystal
