import Q484.HeightFull.TowerDivision

namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [IsAlgClosed L] (W : WeierstrassCurve.Affine K)

theorem n18PowerSurjective (I : Type*)
    (exp : ℂ →+ (Point ((W.baseChange L).baseChange ℂ))) (Λ : ℤ × ℤ →+ ℂ)
    (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) (m : ℤ) (hm : m ≠ 0) :
    Function.Surjective (fun a : I → Point (W.baseChange L) => m • a) := by
  intro P
  have h := divisionOfPeriods W exp Λ hexp hinj exactness m.natAbs (Int.natAbs_pos.mpr hm)
  choose Q hQ using fun i => h (P i)
  have he : (m.natAbs : ℤ) • Q = P := by
    rw [natCast_zsmul]
    funext i
    exact hQ i
  rcases le_total 0 m with hp | hn
  · exact ⟨Q, by simpa only [show (m.natAbs : ℤ) = m by omega] using he⟩
  · refine ⟨-Q, ?_⟩
    change m • (-Q) = P
    rw [smul_neg, ← neg_smul, show -m = (m.natAbs : ℤ) by omega]
    exact he

#print axioms n18PowerSurjective
end
end Q484.Height
