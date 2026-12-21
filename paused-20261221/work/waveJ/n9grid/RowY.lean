import Q484.Criterion.DiscFactorInputs
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Criterion
open Q484.Local Q484.Main Q484.Division Q484.Readout Q484.Geometry
set_option backward.isDefEq.respectTransparency false

theorem grid_row_y_zero_parameter
    {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
    {ρ W : Type} {n N : ℕ} [NeZero N]
    (Z : E.total.left.Opens) (X : ρ → Γ(E.total.left,Z)) (H : ℝ)
    (σ : W → F →ₐ[K] L)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (ep : (Fin n → L) → E.ambientPoints L) (zero : ep 0 = 0)
    (v : Fin n → L) (inside : E.ambientPoints L → Prop)
    (disk : ∀ Y : E.ambientPoints L, N • Y = 0 → inside Y →
      ∀ t : L, ‖t‖ ≤ 1 → rowBound E Z X H (Y + ep (t • v)))
    (accept : W → FullGrid (Fin n) N → Prop)
    (chart : ∀ w y, accept w y → ∀ j,
      inside (receivingPoints E (σ w) (gridBlock 0 label y j))) :
    ∀ w y, accept w y → ∀ j, rowBound E Z X H
      (receivingPoints E (σ w) (gridBlock 0 label y j)) := by
  intro w y hy j
  have torsion (a : Fin n → ZMod N) : N • label a = 0 := by
    rw [← map_nsmul, show N • a = 0 by
      funext i
      simp [Pi.smul_apply, nsmul_eq_mul], map_zero]
  have h : N • receivingPoints E (σ w) (gridBlock 0 label y j) = 0 := by
    rw [← map_nsmul]
    cases j <;> simp [gridBlock, torsion]
  simpa only [zero_smul, zero, add_zero] using
    disk _ h (chart w y hy j) 0 (by simp)

end Q484.Criterion
