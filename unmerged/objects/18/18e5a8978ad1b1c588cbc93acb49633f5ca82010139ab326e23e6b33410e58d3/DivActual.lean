import Q484.Geometry.Milne

namespace Q484.JointCrystal
open Q484.Geometry
open scoped CategoryTheory.MonObj

/-- Apply to the first equivalence produced by Q484.Katz.entry77Rep. -/
theorem cm_div_actual {K L : Type} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] {A : AbelianVariety K} (milne : A.MilneFiniteFlat)
    {E : Type} [AddCommGroup E] (b : A.pointsOver L ≃+ E) :
    ∀ n : ℕ, 0 < n → Function.Surjective (fun z : E => n • z) := by
  intro n hn z
  obtain ⟨y, hy⟩ := A.milne_surjective_over L milne n hn (b.symm z)
  exact ⟨b y, (map_nsmul b y n).symm.trans
    ((congrArg b hy).trans (b.apply_symm_apply z))⟩

end Q484.JointCrystal
