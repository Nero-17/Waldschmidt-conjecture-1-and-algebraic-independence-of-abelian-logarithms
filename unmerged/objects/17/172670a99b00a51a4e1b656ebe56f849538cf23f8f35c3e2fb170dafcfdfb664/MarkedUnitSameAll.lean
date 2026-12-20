import Q484.HeightFull.MarkedUnitSection

namespace Q484.HeightFull
variable {B₀ B T₀ T K F : Type} [AddCommGroup B₀] [Infinite B₀] [AddCommGroup B]
    [AddCommGroup T₀] [AddCommGroup T] [Field K] [Field F]

theorem markedUnitSameAll (j : B₀ →+ B) (jT : T₀ →+ T)
    (p₀ : T₀ →+ B₀) (p : T →+ B) (κ₀ : p₀.ker ≃+ Additive Kˣ)
    (κ : p.ker ≃+ Additive Fˣ) (s₀ : B₀ → T₀) (s : B → T)
    (hs₀ : ∀ a, p₀ (s₀ a) = a) (hs : ∀ a, p (s a) = a)
    (μ₀ : B₀ → B₀ → Additive Kˣ) (μ : B → B → Additive Fˣ)
    (hμ₀ : ∀ a b, κ₀ ⟨s₀ a+s₀ b-s₀ (a+b), by
      change p₀ _ = 0; rw [map_sub,map_add,hs₀,hs₀,hs₀,sub_self]⟩ = μ₀ a b)
    (hμ : ∀ a b, κ ⟨s a+s b-s (a+b), by
      change p _ = 0; rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = μ a b)
    (mapK : Additive Kˣ → Additive Fˣ)
    (hK : ∀ m, jT (κ₀.symm m).val = (κ.symm (mapK m)).val)
    (hcompat : ∀ a b, mapK (μ₀ a b) = μ (j a) (j b))
    (bad : Set B₀) (finite : bad.Finite)
    (good : ∀ b, b ∉ bad → jT (s₀ b) = s (j b)) :
    ∀ b, jT (s₀ b) = s (j b) := by
  intro x
  have inj : Function.Injective (fun a : B₀ => x-a) := by
    intro a b e
    exact sub_right_inj.mp e
  obtain ⟨a,ha⟩ := (finite.union (finite.preimage inj.injOn)).exists_notMem
  let b := x-a
  have ea := good a (fun h => ha (Or.inl h))
  have eb := good b (fun h => ha (Or.inr h))
  have e := hK (μ₀ a b)
  rw [hcompat,← hμ₀,← hμ,AddEquiv.symm_apply_apply,AddEquiv.symm_apply_apply] at e
  change jT (s₀ a+s₀ b-s₀ (a+b)) = s (j a)+s (j b)-s (j a+j b) at e
  rw [map_sub,map_add,ea,eb,← map_add,show a+b=x from add_sub_cancel _ _] at e
  exact sub_right_inj.mp e

#print axioms markedUnitSameAll
end Q484.HeightFull

