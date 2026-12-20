import Q484.JointCrystal.PairRealPoleOriginN7
import Q484.JointCrystal.ManyPairForms
import Q484.JointCrystal.CurvePureTower

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.MarkedProjection Q484.Tubes
set_option maxHeartbeats 1200000

theorem pairRealPolePeriodN7 {ι K L : Type} [Fintype ι] [DecidableEq ι]
    [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {W : Option ι → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (W i) L)
    {d : ℕ} (h : Fin d ≃ Letter ι)
    (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)
    (E : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (hz : ∀ i z, (E i).S z = 0 ↔ (betti i.1).exp z = 0)
    (period : Option ι → Q484.CrystalFull.Frame ℂ)
    (hper : ∀ i, period i 0 0 = (betti i).Λ (1,0))
    (hdet : ∀ i : Option ι, IsUnit (i.elim A U).det)
    (hprod : ∀ i : Option ι, i.elim A U * period i =
      (2 * Real.pi * Complex.I : ℂ) • (1 : Q484.CrystalFull.Frame ℂ)) :
    (∀ i, (E i).S 0 = 0) ∧
    ∃ v : Fin d → ℝ, ∀ i, (E i).S ((manyPairForms h A U).z i (complexify v)) ≠ 0 := by
  apply pairRealPoleOriginN7 betti h A U E hz
  intro i
  have eq := congrArg (fun B : Q484.CrystalFull.Frame ℂ => (i.elim A U)⁻¹ * B) (hprod i)
  rw [← mul_assoc, Matrix.nonsing_inv_mul _ (hdet i), one_mul, mul_smul_comm, mul_one] at eq
  exact (congrArg (fun B : Q484.CrystalFull.Frame ℂ => B 0 0) eq.symm).trans (hper i)

#print axioms pairRealPolePeriodN7
end Q484.JointCrystal
