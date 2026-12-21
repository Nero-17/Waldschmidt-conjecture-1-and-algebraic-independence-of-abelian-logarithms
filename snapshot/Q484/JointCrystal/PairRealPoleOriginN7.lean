import Q484.JointCrystal.PairRealPoleN7
import Q484.JointCrystal.ManyPairForms
import Q484.JointCrystal.CurvePureTower

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.MarkedProjection Q484.Tubes
set_option maxHeartbeats 1200000

theorem pairRealPoleOriginN7 {ι K L : Type} [Fintype ι] [DecidableEq ι]
    [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {W : Option ι → WeierstrassCurve.Affine K}
    (betti : ∀ i, CurveBetti (W i) L)
    {d : ℕ} (h : Fin d ≃ Letter ι)
    (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)
    (E : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (hz : ∀ i z, (E i).S z = 0 ↔ (betti i.1).exp z = 0)
    (hΛ : ∀ i : Option ι, (2 * Real.pi * Complex.I) * (i.elim A U)⁻¹ 0 0 =
      (betti i).Λ (1,0)) :
    (∀ i, (E i).S 0 = 0) ∧
    ∃ v : Fin d → ℝ, ∀ i, (E i).S ((manyPairForms h A U).z i (complexify v)) ≠ 0 := by
  refine ⟨fun i => (hz i 0).mpr (map_zero _), ?_⟩
  let v : Fin d → ℝ := fun j => if (h j).2.1 = 0 then 1 / 2 else 0
  refine ⟨v, ?_⟩
  intro i hi
  obtain ⟨a,ha⟩ := ((betti i.1).exactness _).mp ((hz i _).mp hi)
  have he : a + a = (1,0) := by
    apply (betti i.1).hinj
    rw [map_add, ha, ← hΛ i.1]
    change manyPairRow h A U i 0 (complexify v) +
      manyPairRow h A U i 0 (complexify v) = _
    simp [manyPairRow, Fin.sum_univ_two, LinearMap.smul_apply, complexify, v]
    <;> ring
  have he' : a.1 + a.1 = (1 : ℤ) := congrArg Prod.fst he
  omega

#print axioms pairRealPoleOriginN7
end Q484.JointCrystal
