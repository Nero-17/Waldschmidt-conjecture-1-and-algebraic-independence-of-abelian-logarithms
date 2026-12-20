import Q484.Geometry.Detector
import Q484.Geometry.AbelianTopology
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry

/-- Integer coordinate rows are sufficient for the full-product Kummer image. -/
theorem n7ActualSigmaRows {K L E I : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup E] [DecidableEq I]
    (A : AbelianVariety K) (b : A.pointsOver L ≃+ E) :
    ∃ maps : AddSubgroup ((I → E) →+ E),
      (∀ i, detectorProjection i ∈ maps) ∧
      ∀ f ∈ maps, ∀ i, ∃ u : A.variety ⟶ A.variety,
        ∀ y : A.pointsOver L, (b.symm (f (Pi.single i (b y)))).toMul = y.toMul ≫ u := by
  let maps : AddSubgroup ((I → E) →+ E) :=
    { carrier := {f | ∀ i : I, ∃ n : ℤ, ∀ z : E, f (Pi.single i z) = n • z}
      zero_mem' := by
        intro i
        exact ⟨0, fun z => (zero_smul ℤ z).symm⟩
      add_mem' := by
        intro f g hf hg i
        obtain ⟨a, ha⟩ := hf i
        obtain ⟨c, hc⟩ := hg i
        exact ⟨a+c, fun z => by rw [AddMonoidHom.add_apply, ha, hc, add_smul]⟩
      neg_mem' := by
        intro f hf i
        obtain ⟨a, ha⟩ := hf i
        exact ⟨-a, fun z => by rw [AddMonoidHom.neg_apply, ha, neg_smul]⟩ }
  refine ⟨maps, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      exact ⟨1, fun z => by simp [detectorProjection]⟩
    · exact ⟨0, fun z => by simp [detectorProjection, Pi.single_apply, h]⟩
  · intro f hf i
    obtain ⟨n, hn⟩ := hf i
    refine ⟨A.multiplication n, fun y => ?_⟩
    rw [hn, map_zsmul, AddEquiv.symm_apply_apply, A.multiplication_apply]

#print axioms n7ActualSigmaRows
end Q484.Height
