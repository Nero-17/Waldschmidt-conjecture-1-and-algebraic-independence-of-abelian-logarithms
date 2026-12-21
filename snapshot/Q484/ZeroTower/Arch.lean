import Q484.MixedFull.TowerArchPowerMixed
import Q484.Readout.ArchRowHeight

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.QuantTheta
open NumberField Q484.Geometry Q484.Readout Q484.Local Q484.Division Q484.Mixed

set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

-- §5.2. Only the complex origins over the finitely many embeddings of K occur.
theorem zeroTowerArch {K : Type} [Field K] [NumberField K]
    {A : AbelianVariety K} (E : VectorExtension A)
    {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ) :
    ∃ H : ℝ, ∀ (N : ℕ) [NeZero N] (F : Type) [Field F] [NumberField F] [Algebra K F]
      (_ : Subsingleton (E.ambientPoints F)) (Q : E.ambientPoints F)
      (x : FullGrid (Fin 0) N) (σ : F →+* ℂ),
      rowHeight C Q (0 : (Fin 0 → ZMod N) →+ fieldRows E.total F) x σ ≤ Real.exp H := by
  let values : (K →+* ℂ) × ρ → ℂ := fun a =>
    letI := a.1.toAlgebra
    sectionAt C (C.coord a.2) (0 : fieldRows E.total ℂ)
  let W := max (2 : ℝ) ‖values‖
  have hw : 2 ≤ W := le_max_left _ _
  refine ⟨Real.log W, ?_⟩
  intro N inst F fF nf alg hs Q x σ
  rw [Real.exp_log (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hw)]
  let τ := σ.comp (algebraMap K F)
  letI := τ.toAlgebra
  let ψ : F →ₐ[K] ℂ := { σ with commutes' := fun _ => rfl }
  letI : Subsingleton (fieldRows E.total F) := hs
  let label : (Fin 0 → ZMod N) →+ fieldRows E.total F := 0
  refine archRowHeight C Q label x ψ hw ?_
  intro j u
  rw [Subsingleton.elim (gridBlock Q label x j) 0, map_zero]
  exact (norm_le_pi_norm values (τ, u)).trans (le_max_right _ _)

#print axioms zeroTowerArch
end Q484.QuantTheta
