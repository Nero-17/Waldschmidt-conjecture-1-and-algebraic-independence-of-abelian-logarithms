import Q484.Katz.Entry77ColumnFull
namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal Q484.CrystalFull Matrix Q484.Height.ComplexFactor
open scoped Matrix
theorem entry77ColumnFullSymbol {d : ℕ} (h : Fin d ≃ Letter Unit)
    (U B : Frame ℂ) (m : MarkIndex Empty Empty → ℂ)
    (hu : U.det = modeTau) (hb : B.det ≠ 0)
    (χ q : ∀ _ : Option Unit × Fin 2, Empty → ℂ) :
    let P := manyPairPeriod h U (fun _ => U * B)
    let M := jetSymbol (algebraicMatrix (manyPairIndex h) χ q P (fun _ => false))
    Mᵀ *ᵥ (jetDirection Empty Empty ℂ ∘ entry77ColumnFull h) =
      rawFrame U B m ∘ entry77ColumnFull h := by
  intro P M
  let A := algebraicMatrix (manyPairIndex h) χ q P (fun _ => false)
  have hp : IsUnit P.det := manyPairPeriod_unit h U (fun _ => U*B)
    (hu.symm ▸ tau_ne) (fun _ => by rw [Matrix.det_mul,hu]; exact mul_ne_zero tau_ne hb)
  have ha : IsUnit A.det := algebraic_unit _ _ _ _ _ hp
  have hv (x : Fin (d+1) → ℂ) : A *ᵥ x = P *ᵥ x := by
    funext i
    obtain ⟨j,rfl⟩ := (manyPairIndex h).surjective i
    dsimp only [A]
    rw [algebraic_apply]
    rcases j with _ | (⟨i,r⟩ | ⟨i,t⟩)
    · rfl
    · rfl
    · exact Empty.elim t
  apply (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det A).mpr ha))
  rw [hv (rawFrame U B m ∘ entry77ColumnFull h),show P = manyPairPeriod h U (fun _ => U * B) from rfl,entry77FullRaw h U B m hu hb]
  change A *ᵥ ((jetSymbol A)ᵀ *ᵥ _) = _
  rw [jetSymbol,transpose_smul,transpose_transpose,mulVec_mulVec,Matrix.mul_smul,
      Matrix.mul_nonsing_inv _ ha,smul_mulVec,one_mulVec]
#print axioms entry77ColumnFullSymbol
end Q484.Katz
