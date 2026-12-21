import Q484.MixedFull.MarkedWitness
import Q484.MixedFull.GridLift
import Q484.Readout.JetPolynomial

namespace Q484.OneEquation
open Q484.Mixed Q484.Readout Q484.Main MvPolynomial Matrix
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (K : Type) [Field K] [NumberField K] [Algebra K ℂ] (index : Fin d ≃ Letter ι)

def liftedJet : Matrix (Fin d) (Fin d) (MvPolynomial ι K) :=
  (jetFin index).map (MvPolynomial.map (algebraMap ℚ K))

theorem liftedJet_det : (liftedJet K index).det = 1 := by
  have he : jetFin index = (jetPolynomial ι).submatrix index index := by
    ext a b : 1
    change negativeJetEntry (index a) (index b) = jetPolynomial ι (index a) (index b)
    generalize index a = x
    rcases x with (_ | i | ij) <;> rfl
  unfold liftedJet
  exact ((MvPolynomial.map (algebraMap ℚ K)).map_det (jetFin index)).symm.trans
    (by rw [he, Matrix.det_submatrix_equiv_self, jetPolynomial_det, map_one])

theorem liftedJet_direction (ω : ℂ) (U : Matrix ι ι ℂ) (z : ι → ℂ) :
    direction (liftedJet K index) ((algebraMap ℚ K) ∘ jetDirection ι ℚ ∘ index)
      (algebraMap K ℂ) ((periodDiagonal ω U).submatrix index index) z =
      periodVector ω U z ∘ index := by
  have he : (liftedJet K index).map (eval₂Hom (algebraMap K ℂ) z) =
      (jetFin index).map (eval₂Hom (algebraMap ℚ ℂ) z) := by
    ext a b
    exact eval₂_lift_rat K z _
  have hh : (algebraMap K ℂ) ∘ ((algebraMap ℚ K) ∘ jetDirection ι ℚ ∘ index) =
      (algebraMap ℚ ℂ) ∘ (jetDirection ι ℚ ∘ index) := by
    funext i
    simp only [Function.comp_apply, ← IsScalarTower.algebraMap_apply ℚ K ℂ]
  rw [← jetFin_direction, direction, direction, he, hh]

theorem period_block_det {ω : ℂ} (hω : ω ≠ 0) {U : Matrix ι ι ℂ} (hU : IsUnit U.det) :
    ((periodDiagonal ω U).submatrix index index).det ≠ 0 := by
  rw [Matrix.det_submatrix_equiv_self]
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det U).mpr hU)
  intro x y
  obtain ⟨⟨a,b,c⟩,rfl⟩ := blockColumns.surjective x
  obtain ⟨⟨a',b',c'⟩,rfl⟩ := blockColumns.surjective y
  rw [periodDiagonal_apply, periodDiagonal_apply]
  intro h
  have eq := blockColumns.injective h
  apply congrArg blockColumns
  refine Prod.ext (mul_left_cancel₀ hω (congrArg Prod.fst eq)) (Prod.ext ?_ ?_)
  · exact inj (congrArg (fun x => x.2.1) eq)
  · exact funext fun j => inj (congrArg (fun x => x.2.2 j) eq)

#print axioms liftedJet_det
#print axioms liftedJet_direction
#print axioms period_block_det
end
end Q484.OneEquation
