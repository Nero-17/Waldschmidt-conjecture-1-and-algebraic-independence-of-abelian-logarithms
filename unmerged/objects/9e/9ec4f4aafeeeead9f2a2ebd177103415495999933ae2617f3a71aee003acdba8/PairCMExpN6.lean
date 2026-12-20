import Q484.JointCrystal.Entry75CMLattice22
namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal WeierstrassCurve.Affine

theorem pairCMStableExpN6 {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] {W : WeierstrassCurve.Affine K} (d : CurveBetti W L)
    (ζ : ℂ) (stable : ∀ z, d.exp z = 0 → d.exp (ζ*z) = 0) :
    ∃ f : Point ((W.baseChange L).baseChange ℂ) →+ Point ((W.baseChange L).baseChange ℂ),
      ∀ z, d.exp (ζ*z) = f (d.exp z) := by
  have eq (x y : ℂ) (h : d.exp x = d.exp y) : d.exp (ζ*x) = d.exp (ζ*y) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← mul_sub]
    exact stable _ (by rw [map_sub,h,sub_self])
  choose r hr using d.hexp
  let F := fun x => d.exp (ζ * r x)
  have act (z : ℂ) : d.exp (ζ*z) = F (d.exp z) := eq _ _ (hr _).symm
  refine ⟨{ toFun := F, map_zero' := ?_, map_add' := ?_ },act⟩
  · simpa using (act 0).symm
  · intro x y
    obtain ⟨s,rfl⟩ := d.hexp x
    obtain ⟨t,rfl⟩ := d.hexp y
    rw [← map_add, ← act, ← act, ← act, mul_add, map_add]

theorem pairCMExpN6 {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] {W : WeierstrassCurve.Affine K} (d : CurveBetti W L)
    (ζ ω : ℂ) (hζ : ζ^2 + ζ + 1 = 0)
    (hex : ∀ z, d.exp z = 0 ↔ ∃ a b : ℤ, z = ω * (a + (b : ℂ)*ζ)) :
    ∃ f : Point ((W.baseChange L).baseChange ℂ) →+ Point ((W.baseChange L).baseChange ℂ),
      ∀ z, d.exp (ζ*z) = f (d.exp z) := by
  have stable (z : ℂ) (hz : d.exp z = 0) : d.exp (ζ*z) = 0 := by
    obtain ⟨a,b,rfl⟩ := (hex z).mp hz
    apply (hex _).mpr
    refine ⟨-b,a-b,?_⟩
    push_cast
    linear_combination ω * (b : ℂ) * hζ
  exact pairCMStableExpN6 d ζ stable

#print axioms pairCMStableExpN6
#print axioms pairCMExpN6
end Q484.Crystal.NeroFirstCopy

