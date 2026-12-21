import JHeightField
import JHeightExtension

namespace Q484.AddChange

/-- One field contains both the original coordinates and their ratios.
The same witness gives the absolute height after every finite base change. -/
theorem heightCoordinatesField_normalize {K I : Type} [Field K] [NumberField K]
    [Fintype I] (x : I → AlgebraicClosure K) (b : I) (hb : x b ≠ 0) :
    ∃ (T : IntermediateField K (AlgebraicClosure K)) (_ : NumberField T)
      (y : I → T), (∀ i, T.val (y i) = x i) ∧ y b ≠ 0 ∧
      (∀ i, T.val (y i / y b) = x i / x b) ∧
      ∀ (L : Type) [Field L] [NumberField L] (σ : T →+* L),
        affineHeight (fun i => σ (y i / y b)) =
          Height.logHeight y / Module.finrank ℚ T := by
  obtain ⟨T, nf, y, hy⟩ := heightCoordinatesField x
  letI : NumberField T := nf
  have h : y b ≠ 0 := by
    intro he
    exact hb ((hy b).symm.trans (by rw [he, map_zero]))
  refine ⟨T, nf, y, hy, h, ?_, ?_⟩
  · intro i
    rw [map_div₀, hy, hy]
  intro L _ _ σ
  have one : (fun i => σ (y i / y b)) b = 1 := by
    change σ (y b / y b) = 1
    rw [div_self h, map_one]
  have eq : (fun i => σ (y i / y b)) = (σ (y b))⁻¹ • (fun i => σ (y i)) := by
    funext i
    change σ (y i / y b) = (σ (y b))⁻¹ * σ (y i)
    rw [map_div₀, div_eq_mul_inv, mul_comm]
  rw [affineHeight_eq_of_one_coord _ b one, eq]
  exact Q484.HeightExtension.projectiveHeight_embedding σ y b h _
    (inv_ne_zero ((map_eq_zero_iff σ σ.injective).not.mpr h))

end Q484.AddChange
