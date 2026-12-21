import Q484.Criterion.DiscFactorInputs
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Criterion
open Q484.Local Q484.Main Q484.Division Q484.Readout Q484.Geometry
set_option backward.isDefEq.respectTransparency false

theorem grid_row_q_marked_parameter
    {K F L : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
    {ρ W : Type} {n N : ℕ} [NeZero N]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (hpN : ¬ p ∣ N)
    (Q : fieldRows E.total F) (b : W → Fin n → ZMod N)
    (Z : E.total.left.Opens) (X : ρ → Γ(E.total.left,Z)) (H : ℝ)
    (σ : W → F →ₐ[K] L)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (ep : (Fin n → L) → E.ambientPoints L) (zero : ep 0 = 0)
    (v : Fin n → L) (inside : E.ambientPoints L → Prop)
    (disk : ∀ Y : E.ambientPoints L, N • Y = 0 → inside Y →
      ∀ t : L, ‖t‖ ≤ 1 → rowBound E Z X H (Y + ep (t • v)))
    (marked : ∀ w (x : FullGrid (Fin n) N), receivingPoints E (σ w) (gridBlock Q label x none) =
      receivingPoints E (σ w) (gridBlock 0 label (discShear (b w) x) none) +
        ep (((x.1.val : L)/N) • v))
    (accept : W → FullGrid (Fin n) N → Prop)
    (chart : ∀ w y, accept w y → ∀ j,
      inside (receivingPoints E (σ w) (gridBlock 0 label y j))) :
    ∀ w x, accept w (discShear (b w) x) → ∀ j, rowBound E Z X H
      (receivingPoints E (σ w) (gridBlock Q label x j)) := by
  intro w x hy j
  let y := discShear (b w) x
  have torsion (a : Fin n → ZMod N) : N • label a = 0 := by
    rw [← map_nsmul, show N • a = 0 by
      funext i
      simp [Pi.smul_apply, nsmul_eq_mul], map_zero]
  have h : N • receivingPoints E (σ w) (gridBlock 0 label y j) = 0 := by
    rw [← map_nsmul]
    cases j <;> simp [gridBlock, torsion]
  have bound := disk _ h (chart w y hy j)
  cases j with
  | some i =>
    change rowBound E Z X H (receivingPoints E (σ w) (gridBlock 0 label y (some i)))
    simpa only [zero_smul, zero, add_zero] using bound 0 (by simp)
  | none =>
    rw [marked]
    apply bound
    have hu : ‖(N : L)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] L) N, norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpN)
    rw [norm_div, hu, div_one]
    exact (local_norm p L).2.2.2 x.1.val

end Q484.Criterion
#print axioms Q484.Criterion.grid_row_q_marked_parameter
