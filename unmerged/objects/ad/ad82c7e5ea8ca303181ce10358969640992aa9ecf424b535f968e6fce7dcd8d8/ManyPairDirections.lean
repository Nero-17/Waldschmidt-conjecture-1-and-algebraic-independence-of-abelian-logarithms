import Q484.JointCrystal.ManyPairForms
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height.MarkedProjection Q484.FourierCut
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)

theorem manyPairDirections (hA : A.det ≠ 0) (hU : ∀ i, (U i).det ≠ 0)
    {L F : Type} [Field L] [Field F] [Algebra L F]
    [CharZero F] (τ : F →ₐ[ℚ] ℂ)
    (E : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty)) :
    let M := manyBoxBasis h A U
    let P := manyPairForms h A U
    let a := manyPairUnit h L
    ∃ B₁ : ℝ, 1 ≤ B₁ ∧ (∀ i j, ‖M i j‖ ≤ B₁) ∧
      (∀ l, P.x (symbolDirections M l) = τ (algebraMap L F (a l).scalar)) ∧
      (∀ i l, P.z i (symbolDirections M l) = τ (algebraMap L F ((a l).z i))) ∧
      (∀ i l, P.t i (symbolDirections M l) = τ (algebraMap L F ((a l).t i))) ∧
      (∀ i j l, P.γ i j (symbolDirections M l) =
        τ (algebraMap L F ((a l).alpha i j)) - (E i).ζ ((E i).q i j) * τ (algebraMap L F ((a l).z i)) +
        (E i).q i j * τ (algebraMap L F ((a l).t i))) := by
  intro M P a
  obtain ⟨B,_,hb,_,hm,_⟩ := manyPairInverse h A U hA hU 0
  refine ⟨B,hb,hm,?_,?_,?_,fun _ j => Empty.elim j⟩
  · intro l
    simp [P,manyPairForms,a,manyPairUnit]
  · intro i l
    simp [P,M,a,manyPairForms,manyPairUnit,manyPairRow_direction h A U hA hU,apply_ite]
  · intro i l
    simp [P,M,a,manyPairForms,manyPairUnit,manyPairRow_direction h A U hA hU,apply_ite]

#print axioms manyPairDirections
end
end Q484.JointCrystal
