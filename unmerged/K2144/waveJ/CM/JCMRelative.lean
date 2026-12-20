import JCMExtend

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

theorem cm_extend_preserving_kummer_range [IsAlgClosed L] {A : AbelianVariety K}
    (milne : A.MilneFiniteFlat) (b : A.pointsOver L ≃+ El) (P : I → W.Point)
    (first : Nat.Primes → I → El)
    (chosen : ∀ l i, l.val • first l i = weierstrassBasePoint W L (P i))
    (q : Nat.Primes → ℕ → I → El)
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint W L (P i))
    (qs : ∀ l n i, l.val • q l (n+1) i = q l n i) :
    ∃ (tower : Nat.Primes → ℕ → I → El)
      (start : ∀ l i, l.val • tower l 0 i = weierstrassBasePoint W L (P i))
      (step : ∀ l n i, l.val • tower l (n+1) i = tower l n i),
      (∀ l, tower l 0 = first l) ∧
      (adelicKummerMap W L P tower start step).range =
        (adelicKummerMap W L P q hq qs).range := by
  obtain ⟨tower, agree, start, step⟩ :=
    cm_extend_chosen_first_layer W milne b P first chosen
  refine ⟨tower, start, step, agree, ?_⟩
  rw [adelicKummerMap_independent W L P tower start step q hq qs]

end Q484.JointCrystal
