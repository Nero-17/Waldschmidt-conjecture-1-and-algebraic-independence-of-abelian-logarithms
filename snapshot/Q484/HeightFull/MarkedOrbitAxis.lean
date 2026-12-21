import Q484.HeightComplex.FactorModeStopped
import Q484.Smooth.GlobalCosetDirection

namespace Q484.Height.ComplexFactor
open Q484.Crystal Q484.Smooth MarkedProjection
open scoped Matrix
noncomputable section

variable {d : ℕ} {I : Type} [LinearOrder I] (idx : Fin d ≃ Col I (PairIndex I))

def orbitAxis (F : Type) [Field F] (a : ℕ) (x : Fin a → Fin d) : F :=
  if ∀ t, twistAxis (idx (x t)) = 1 then 1 else 0

theorem orbitAxis_map {K F : Type} [Field K] [Field F] (σ : K →+* F)
    (a : ℕ) (x : Fin a → Fin d) :
    σ (orbitAxis idx K a x) = orbitAxis idx F a x := by
  unfold orbitAxis
  split <;> simp

theorem orbitAxis_values (a : ℕ) (x : Fin a → Fin d) :
    orbitAxis idx ℂ a x = ∏ t, twistAxis (idx (x t)) := by
  unfold orbitAxis
  split
  · next h => simp [h]
  · next h =>
      obtain ⟨t,ht⟩ := not_forall.mp h
      have aux (j : Col I (PairIndex I)) (h : twistAxis j ≠ 1) : twistAxis j = 0 := by
        cases j <;> simp [twistAxis,Matrix.one_apply] at h ⊢ <;> simp [h]
      exact (Finset.prod_eq_zero (Finset.mem_univ t) (aux _ ht)).symm

theorem orbitAxis_norm {F : Type} [Field F] (σ : F →+* ℂ) (a : ℕ) (x : Fin a → Fin d) :
    ‖σ (orbitAxis idx F a x)‖ ≤ 1 := by
  rw [orbitAxis_map]
  unfold orbitAxis
  split <;> simp

theorem orbitAxis_integral (F : Type) [Field F] [CharZero F] (a : ℕ) (x : Fin a → Fin d) :
    (1:F) * orbitAxis idx F a x ∈ (integralClosure ℤ F).toSubring := by
  rw [one_mul]
  unfold orbitAxis
  split
  · exact one_mem _
  · exact zero_mem _

theorem orbitAxis_transform {F : Type} [Field F] (σ : F →+* ℂ) (a : ℕ)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau)
    (b : I → Fin 2 → ℂ) (γ χ q : PairIndex I → ℂ) (u : ℂ) :
    globalFullTransform (fun _ : Fin a => jetSymbol (fullAlgebraic idx.symm Ω b γ χ q))
      (fun x => σ (orbitAxis idx F a x)) =
    fun x => ∏ t, stopped idx.symm Ω b γ u (x t) := by
  funext x
  simp only [orbitAxis_map,orbitAxis_values]
  rw [globalFullTransform_pure _ (fun (_ : Fin a) j => twistAxis (idx j))]
  exact Finset.prod_congr rfl fun t _ => congrFun (jetSymbol_stopped idx.symm Ω b γ χ q hΩ u) (x t)

#print axioms orbitAxis_transform
#print axioms orbitAxis_norm
#print axioms orbitAxis_integral
end
end Q484.Height.ComplexFactor
