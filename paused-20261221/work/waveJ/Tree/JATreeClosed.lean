import JZTreeCommon
import JATreeConstant
import JZTreeDiscrete
import JWTreeDiff
import JTreeAbel

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj

open Filter Topology

theorem commonZeros_of_closed_curve
    {k F C : Type} [Field k] [Field F] [Field C]
    [Algebra k F] [Algebra k C] [Algebra F C] [IsScalarTower k F C]
    [IsAlgClosed F] (quotient : AbelianVariety k) (milne : quotient.MilneFiniteFlat)
    {A X V K : Type*} [AddCommGroup A] [AddCommGroup V]
    [Field K] [Module K V] [CharZero K]
    (Γ : AddSubgroup A) (f : X → A) (q : A →+ quotient.pointsOver F)
    (onto : Function.Surjective q) (L : A →+ V)
    (kernel : ∀ a, q a = 0 → a ∈ logPreimage Γ L K)
    (subvariety : AddSubgroup A → Prop) (geometric : subvariety q.ker)
    (generates : ∀ H : AddSubgroup A, subvariety H →
      (∀ x y, f x - f y ∈ H) → H = ⊤)
    [TopologicalSpace X] [PreirreducibleSpace X]
    [TopologicalSpace (quotient.pointsOver F)] [T1Space (quotient.pointsOver F)]
    (continuous : Continuous (q ∘ f))
    (closed : IsClosed (Set.range (q ∘ f)))
    (finite : ∀ s : Set (quotient.pointsOver F), IsClosed s → s ≠ Set.univ → s.Finite)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NoncompactSpace W]
    [TopologicalSpace (quotient.pointsOver C)] [CompactSpace (quotient.pointsOver C)]
    (expMap : W →+ quotient.pointsOver C) (hc : Continuous expMap)
    (ho : IsOpenMap expMap) (hs : Function.Surjective expMap)
    (hloc : ∃ U ∈ 𝓝 (0 : W), Set.InjOn expMap U) :
    Function.Surjective (q ∘ f) ∧
      (∀ x : X, (∃ n : ℕ, 0 < n ∧ n • q (f x) = 0) → x ∈ commonZeros Γ f L K) ∧
      (commonZeros Γ f L K).Infinite := by
  refine commonZeros_of_quotient_exp quotient milne Γ f q onto L kernel
    subvariety geometric generates ?_ expMap hc ho hs hloc
  by_cases h : Set.range (q ∘ f) = Set.univ
  · exact Or.inr (Set.range_eq_univ.mp h)
  · exact Or.inl (tree_constant_of_finite_image (q ∘ f) continuous (finite _ closed h))

end Q484.Curve
