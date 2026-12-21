import JWTreeDiff
import JTreeDivision

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem commonZeros_of_difference_milne
    {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed F]
    {A : AbelianVariety k} (milne : A.MilneFiniteFlat)
    {E : Type} [AddCommGroup E] (b : A.pointsOver F ≃+ E)
    {X Y V K : Type*} [AddCommGroup Y] [AddCommGroup V]
    [Field K] [Module K V] [CharZero K]
    (Γ : AddSubgroup E) (f : X → E)
    (q : E →+ Y) (onto : Function.Surjective q) (L : E →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (subvariety : AddSubgroup E → Prop) (geometric : subvariety q.ker)
    (generates : ∀ H : AddSubgroup E, subvariety H →
      (∀ x y, f x - f y ∈ H) → H = ⊤)
    (curve : (∀ x y, q (f x) = q (f y)) ∨ Function.Surjective (q ∘ f))
    {p : ℕ} (hp : 0 < p) (branch : ∃ y : Y, y ≠ 0 ∧ p • y = 0) :
    Function.Surjective (q ∘ f) ∧
      (∀ x : X, (∃ n : ℕ, 0 < n ∧ n • q (f x) = 0) → x ∈ commonZeros Γ f L K) ∧
      (commonZeros Γ f L K).Infinite := by
  obtain ⟨y, hy, h⟩ := branch
  letI : Nontrivial Y := ⟨⟨y, 0, hy⟩⟩
  apply commonZeros_of_difference_generation Γ f q onto L kernel subvariety geometric
    generates curve
  refine abel_torsion_from_division hp ?_ ⟨y, hy, h⟩
  intro z
  obtain ⟨a, rfl⟩ := onto z
  obtain ⟨c, hc⟩ := Q484.JointCrystal.cm_div_actual milne b p hp a
  exact ⟨q c, (map_nsmul q c p).symm.trans (congrArg q hc)⟩

end Q484.Curve
