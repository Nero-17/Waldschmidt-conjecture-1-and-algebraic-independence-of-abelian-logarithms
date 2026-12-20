import Q484.HeightComplex.FactorModeTwist

namespace Q484.Height.ComplexFactor
open Q484.Crystal MarkedProjection
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {d : ℕ} {I : Type} [LinearOrder I]
  (f : Col I (PairIndex I) ≃ Fin d)
  (Ω : Matrix (Fin 2) (Fin 2) ℂ)
  (b : I → Fin 2 → ℂ) (γ χ q : PairIndex I → ℂ)

def fullAlgebraic := algebraicMatrix ((modeColumns I).trans f) (centerExtend χ)
  (centerExtend q) (fullPeriods f Ω b γ) (columnFlip ∘ f.symm)

theorem fullAlgebraic_unit (hΩ : Ω.det = twistTau) :
    IsUnit (fullAlgebraic f Ω b γ χ q).det :=
  algebraic_unit _ _ _ _ _ (analytic_unit _ _ _ _ (by rw [hΩ]; exact isUnit_iff_ne_zero.mpr tau_ne))

theorem stopped_algebraic (hΩ : Ω.det = twistTau) (u : ℂ) :
    fullAlgebraic f Ω b γ χ q *ᵥ stopped f Ω b γ u =
      modeTau • (twistAxis ∘ f.symm) := by
  funext k
  obtain ⟨a,rfl⟩ := ((modeColumns I).trans f).surjective k
  rw [fullAlgebraic, algebraic_apply, stopped_analytic f Ω b γ hΩ u]
  rcases a with _ | (⟨i,t⟩|⟨i,j⟩)
  · rfl
  · rfl
  · cases i with
    | inr _ => exact Empty.elim j
    | inl i => simp [shearRow,logIndex,centerIndex,modeColumns,twistAxis]

theorem jetSymbol_stopped (hΩ : Ω.det = twistTau) (u : ℂ) :
    (jetSymbol (fullAlgebraic f Ω b γ χ q))ᵀ *ᵥ (twistAxis ∘ f.symm) =
      stopped f Ω b γ u := by
  rw [jetSymbol, Matrix.transpose_smul, Matrix.transpose_transpose,
    Matrix.smul_mulVec, ← Matrix.mulVec_smul, ← stopped_algebraic f Ω b γ χ q hΩ u,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (fullAlgebraic_unit f Ω b γ χ q hΩ),
    Matrix.one_mulVec]

end
end Q484.Height.ComplexFactor

