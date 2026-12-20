import Q484.CrystalFull.Deuring72CMAll
import Q484.Crystal.WeierstrassJ

namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve

/-- The curve chosen over the algebraic valuation ring works for every
embedding and every local generic fibre with the prescribed invariant. -/
theorem deuring72_generic_pair_curve {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [Field L] [IsAlgClosed L] [Infinite L] [DecidableEq L]
    (B : ValuationSubring K) (j : B) :
    ∃ (W : WeierstrassCurve B) (hW : W.IsElliptic),
      letI := hW
      W.c₄^3 = j * W.Δ ∧
      ∀ (ι : B →+* L) (T : WeierstrassCurve L) [T.IsElliptic], T.j = ι j →
        ∃ v : VariableChange L, v • W.map ι = T := by
  obtain ⟨W,hW,h⟩ := deuring72_all_good_models B j
  letI : W.IsElliptic := hW
  refine ⟨W,hW,h,?_⟩
  intro ι T _ hj
  apply exists_variableChange_of_j_eq (W.map ι) T
  rw [hj]
  apply mul_right_cancel₀ (W.map ι).isUnit_Δ.ne_zero
  have eq : (W.map ι).c₄^3 = (W.map ι).j * (W.map ι).Δ := by
    rw [WeierstrassCurve.j, ← (W.map ι).coe_Δ', mul_right_comm, Units.inv_mul, one_mul]
  rw [← eq,map_c₄,map_Δ,← map_pow,h,map_mul]

end Q484.CrystalFull


