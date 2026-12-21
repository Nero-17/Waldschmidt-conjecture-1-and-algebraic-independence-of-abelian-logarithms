import Q484.JointCrystal.PairRealPolePeriodN7

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.MarkedProjection Q484.Tubes Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 1200000

theorem pairRealPolePeriod23 {ι K L : Type} [Fintype ι] [DecidableEq ι]
    [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {W : Option ι → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (W i) L)
    {d p : ℕ} (hd : 0 < d) (h : Fin d ≃ Letter ι)
    (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)
    (E : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (hz : ∀ i z, (E i).S z = 0 ↔ (betti i.1).exp z = 0)
    (period : Option ι → Q484.CrystalFull.Frame ℂ)
    (hper : ∀ i, period i 0 0 = (betti i).Λ (1,0))
    (hdet : ∀ i : Option ι, IsUnit (i.elim A U).det)
    (hprod : ∀ i : Option ι, i.elim A U * period i =
      (2 * Real.pi * Complex.I : ℂ) • (1 : Q484.CrystalFull.Frame ℂ))
    (x : Fin p → Fin d → ℂ) :
    let z := (manyPairForms h A U).z
    let f := fun a (y : Fin d → ℂ) => ∏ i,
      if (E i).S (z i (x a)) = 0 then z i y - z i (x a) else 1
    (∀ a y, f a y = 0 ↔ ∃ i, (E i).S (z i (x a)) = 0 ∧ z i y = z i (x a)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N M : ℕ) [NeZero N] (η : ℝ),
      1 ≤ (M : ℝ) → C ≤ M → 8 * η ≤ ((M : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      ∀ j, (siteTube N η {u | ‖f j (complexify u)‖ < η}).card * M ^ 40 ≤
        Fintype.card (Fin d → Fin N) := by
  have regular := pairRealPolePeriodN7 betti h A U E hz period hper hdet hprod
  exact pairRealPoleN7 hd (manyPairForms h A U) E regular.1 regular.2 x

#print axioms pairRealPolePeriod23
end Q484.JointCrystal
