import Q484.JointCrystal.ManyPairForms
import Q484.JointCrystal.PairRealJetInputN7

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.FourierCut

theorem pairRealJetFrame23 {S L F : Type} [Fintype S] [DecidableEq S]
    [Field L] [Field F] [NumberField F] [Algebra L F]
    {d : ℕ} (h : Fin d ≃ Letter S)
    (A : Q484.CrystalFull.Frame ℂ) (U : S → Q484.CrystalFull.Frame ℂ)
    (hdet : ∀ i : Option S, IsUnit (i.elim A U).det)
    (τ : F →ₐ[ℚ] ℂ) :
    let v := symbolDirections (manyBoxBasis h A U)
    (∀ l, (manyPairForms h A U).x (v l) = τ (algebraMap L F (manyPairUnit h L l).scalar)) ∧
    (∀ i l, (manyPairForms h A U).z i (v l) = τ (algebraMap L F ((manyPairUnit h L l).z i))) ∧
    (∀ i l, (manyPairForms h A U).t i (v l) = τ (algebraMap L F ((manyPairUnit h L l).t i))) := by
  intro v
  have ha : A.det ≠ 0 := (hdet none).ne_zero
  have hu : ∀ i, (U i).det ≠ 0 := fun i => (hdet (some i)).ne_zero
  refine ⟨fun l => ?_, fun i l => ?_, fun i l => ?_⟩
  · simp [manyPairForms, manyPairUnit]
  · simp only [manyPairForms, manyPairUnit, v, manyPairRow_direction h A U ha hu,
      apply_ite (algebraMap L F), apply_ite τ, map_one, map_zero]
  · simp only [manyPairForms, manyPairUnit, v, manyPairRow_direction h A U ha hu,
      apply_ite (algebraMap L F), apply_ite τ, map_one, map_zero]

#print axioms pairRealJetFrame23
end Q484.JointCrystal
