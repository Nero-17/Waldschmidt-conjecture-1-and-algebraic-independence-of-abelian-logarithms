import Q484.JointCrystal.CurveIndependent
import Q484.JointCrystal.CurveComplexPresentation
namespace Q484.JointCrystal
open Q484.Geometry WeierstrassCurve.Affine

/-- Only the restrictions of the quasi-projection to the coordinate
copies need to be integer multiplications. -/
theorem curveKummerProjection {I K L : Type} [Fintype I] [DecidableEq I]
    [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ] [IsAlgClosed L]
    {W : WeierstrassCurve.Affine K} (moving : CurvePresentation W L)
    (H : AddSubgroup (I → Point (W.baseChange L)))
    (n : ℕ) (hn : 0 < n)
    (q : (I → Point (W.baseChange L)) →+ (I → Point (W.baseChange L)))
    (mem : ∀ x, q x ∈ H)
    (res : ∀ x ∈ H, q x = n • x)
    (rows : ∀ i j : I, ∃ a : ℤ, ∀ z, q (Pi.single j z) i = a • z)
    (proper : H ≠ ⊤) :
    ∃ c : I → ℤ, c ≠ 0 ∧ ∀ x ∈ H, ∑ i, c i • x i = 0 := by
  have diff : ∃ x i, q x i ≠ n • x i := by
    by_contra! he
    apply proper
    apply top_unique
    intro y _
    choose z hz using fun j => moving.div n hn (y j)
    have eq : q z = y := funext fun j => (he z j).trans (hz j)
    exact eq ▸ mem z
  obtain ⟨x, i, hi⟩ := diff
  let f := (detectorProjection i).comp q - n • (detectorProjection i)
  have hf : ∀ j : I, ∃ a : ℤ, ∀ z, f (Pi.single j z) = a • z := by
    intro j
    obtain ⟨a,ha⟩ := rows i j
    refine ⟨a - if i = j then (n : ℤ) else 0, fun z => ?_⟩
    change q (Pi.single j z) i - n • (Pi.single j z : I → Point (W.baseChange L)) i = _
    rw [ha, sub_smul]
    by_cases e : i = j <;> simp [Pi.single_apply, e]
  obtain ⟨c,hc⟩ := curve_row_of_inclusions f hf
  refine ⟨c, ?_, fun y hy => ?_⟩
  · intro hz
    apply hi
    apply sub_eq_zero.mp
    change f x = 0
    simp [hc, hz]
  · rw [← hc]
    change q y i - n • y i = 0
    rw [res y hy, Pi.smul_apply, sub_self]

#print axioms curveKummerProjection
end Q484.JointCrystal
