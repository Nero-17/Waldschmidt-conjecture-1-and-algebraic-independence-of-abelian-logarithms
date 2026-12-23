import Q484.Geometry.UniversalQuotient
import Mathlib.LinearAlgebra.Basis.Prod

namespace Q484.Geometry
open Module

/-- The same algebraic section lifts the quotient basis and translates every fibre. -/
theorem U1Quotient {K V W ι κ : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f)
    (b : Basis ι K W) (c : Basis κ K (LinearMap.ker f)) :
    ∃ (s : W →ₗ[K] V) (B : Basis (ι ⊕ κ) K V),
      (∀ y, f (s y) = y) ∧
      (∀ i, B (.inl i) = s (b i)) ∧
      (∀ j, B (.inr j) = (c j : V)) ∧
      ∀ x y, f x = y ↔ ∃! z : LinearMap.ker f, x = s y + (z : V) := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have h : ∀ y, f (s y) = y := fun y => DFunLike.congr_fun hs y
  let p : W × LinearMap.ker f →ₗ[K] V := s.coprod (LinearMap.ker f).subtype
  have hp (u : W × LinearMap.ker f) : p u = s u.1 + (u.2 : V) := rfl
  have fp (u : W × LinearMap.ker f) : f (p u) = u.1 := by
    rw [hp, map_add, h, LinearMap.mem_ker.mp u.2.property, add_zero]
  have bij : Function.Bijective p := by
    constructor
    · intro u v huv
      have he : u.1 = v.1 := by rw [← fp u, ← fp v, huv]
      rw [hp, hp, he] at huv
      exact Prod.ext he (Subtype.ext (add_left_cancel huv))
    · intro x
      refine ⟨(f x, ⟨x - s (f x), LinearMap.mem_ker.mpr ?_⟩), ?_⟩
      · rw [map_sub, h, sub_self]
      · change s (f x) + (x - s (f x)) = x
        rw [add_comm, sub_add_cancel]
  let e := LinearEquiv.ofBijective p bij
  refine ⟨s, (b.prod c).map e, h, ?_, ?_, ?_⟩
  · intro i
    change p (b.prod c (.inl i)) = _
    simp [hp, Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd]
  · intro j
    change p (b.prod c (.inr j)) = _
    simp [hp, Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd]
  · intro x y
    constructor
    · intro hxy
      refine ⟨⟨x - s y, LinearMap.mem_ker.mpr (by rw [map_sub, hxy, h, sub_self])⟩,
        ?_, ?_⟩
      · change x = s y + (x - s y)
        rw [add_comm, sub_add_cancel]
      · intro z hz
        apply Subtype.ext
        change (z : V) = x - s y
        rw [hz, add_comm, add_sub_cancel_right]
    · rintro ⟨z, hz, _⟩
      rw [hz, map_add, h, LinearMap.mem_ker.mp z.property, add_zero]

end Q484.Geometry
