import Q484.CrystalFull.Descend72GroupN7
import Q484.Crystal.ClosedExt

open CategoryTheory.Limits CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
open Q484.Crystal

theorem descend72GroupDense23 {S X T : Scheme.{0}}
    (m : X ⟶ T) (b : T ⟶ S) [IsSeparated b]
    (μ : pullback (m ≫ b) (m ≫ b) ⟶ X) (ν : pullback b b ⟶ T)
    [IsReduced (pullback (m ≫ b) (m ≫ b))]
    [Flat (pullback.fst (m ≫ b) (m ≫ b) ≫ m ≫ b)]
    (η : S) (generic : ∀ s : S, η ⤳ s)
    (hμ : μ ≫ m ≫ b = pullback.fst (m ≫ b) (m ≫ b) ≫ m ≫ b)
    (hν : ν ≫ b = pullback.fst b b ≫ b)
    (agree : ∀ x : ↥(pullback (m ≫ b) (m ≫ b) : Scheme.{0}),
      (pullback.fst (m ≫ b) (m ≫ b) ≫ m ≫ b) x = η →
      (pullback (m ≫ b) (m ≫ b)).fromSpecResidueField x ≫ (μ ≫ m) =
      (pullback (m ≫ b) (m ≫ b)).fromSpecResidueField x ≫
        (traceCurveSquare (m ≫ b) b m rfl ≫ ν)) :
    μ ≫ m = traceCurveSquare (m ≫ b) b m rfl ≫ ν := by
  let p := pullback.fst (m ≫ b) (m ≫ b) ≫ m ≫ b
  refine ext_of_fromSpecResidueField_eq _ _ b {x | p x = η} ?_ agree ?_
  · intro x
    have h : ∃ y, y ⤳ x ∧ p y = η := by
      have hg := Flat.generalizingMap p
      unfold GeneralizingMap at hg
      first
      | obtain ⟨y,hy,he⟩ := @hg x η (generic (p x))
        exact ⟨y, by assumption, by assumption⟩
      | obtain ⟨y,hy,he⟩ := @hg η x (generic (p x))
        exact ⟨y, by assumption, by assumption⟩
    obtain ⟨z,hz,hη⟩ := h
    exact closure_mono (Set.singleton_subset_iff.mpr hη :
      ({z} : Set ↥(pullback (m ≫ b) (m ≫ b) : Scheme.{0})) ⊆ {w | p w = η}) hz.mem_closure
  · rw [Category.assoc, hμ, Category.assoc, hν]
    simp only [traceCurveSquare, pullback.lift_fst_assoc, Category.assoc]

#print axioms descend72GroupDense23
end Q484.CrystalFull
