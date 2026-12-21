import JYTreeCommon
import JZTreeDiscrete
import JWTreeDiff
import JTreeAbel

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj

open Filter Topology

theorem commonZeros_of_quotient_exp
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
    (curve : (∀ x y, q (f x) = q (f y)) ∨ Function.Surjective (q ∘ f))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NoncompactSpace W]
    [TopologicalSpace (quotient.pointsOver C)] [CompactSpace (quotient.pointsOver C)]
    (expMap : W →+ quotient.pointsOver C) (hc : Continuous expMap)
    (ho : IsOpenMap expMap) (hs : Function.Surjective expMap)
    (hloc : ∃ U ∈ 𝓝 (0 : W), Set.InjOn expMap U) :
    Function.Surjective (q ∘ f) ∧
      (∀ x : X, (∃ n : ℕ, 0 < n ∧ n • q (f x) = 0) → x ∈ commonZeros Γ f L K) ∧
      (commonZeros Γ f L K).Infinite := by
  apply commonZeros_of_geometric_quotient (C := C) quotient milne Γ f q onto L
    kernel subvariety geometric generates curve
  apply compact_discrete_two_branch expMap hc ho hs
  obtain ⟨U, hU, hi⟩ := hloc
  filter_upwards [hU] with v hv
  intro hz
  exact hi hv (mem_of_mem_nhds hU) (hz.trans (map_zero expMap).symm)

end Q484.Curve
