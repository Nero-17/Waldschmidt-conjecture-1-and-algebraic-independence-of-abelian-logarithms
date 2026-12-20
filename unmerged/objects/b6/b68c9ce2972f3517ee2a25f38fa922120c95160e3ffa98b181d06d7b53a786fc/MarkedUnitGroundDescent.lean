import Q484.HeightFull.MarkedUnitSection

namespace Q484.HeightFull
variable {B₀ B T₀ T K F : Type} [AddCommGroup B₀] [Infinite B₀] [AddCommGroup B]
    [AddCommGroup T₀] [AddCommGroup T] [Field K] [Field F]

theorem markedGroundDescent (j : B₀ →+ B) (jT : T₀ →+ T)
    (p₀ : T₀ →+ B₀) (p : T →+ B) (κ₀ : p₀.ker ≃+ Additive Kˣ)
    (κ : p.ker ≃+ Additive Fˣ) (s₀ : B₀ → T₀) (s : B → T)
    (hs₀ : ∀ a, p₀ (s₀ a) = a) (hs : ∀ a, p (s a) = a)
    (μ₀ : B₀ → B₀ → Additive Kˣ) (μ : B → B → Additive Fˣ)
    (hμ : ∀ a b, κ ⟨s a+s b-s (a+b), by
      change p _ = 0; rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = μ a b)
    (mapK : Additive Kˣ → Additive Fˣ)
    (inj : Function.Injective mapK)
    (hK : ∀ m, jT (κ₀.symm m).val = (κ.symm (mapK m)).val)
    (hcompat : ∀ a b, mapK (μ₀ a b) = μ (j a) (j b))
    (bad : Set B₀) (finite : bad.Finite)
    (good : ∀ b, b ∉ bad → jT (s₀ b) = s (j b)) :
    ∃ (secK : B₀ → T₀) (hsK : ∀ a, p₀ (secK a) = a),
      (∀ a, a ∉ bad → secK a = s₀ a) ∧ (∀ a, jT (secK a) = s (j a)) ∧
      ∀ a b, κ₀ ⟨secK a+secK b-secK (a+b), by
        change p₀ _ = 0; rw [map_sub,map_add,hsK,hsK,hsK,sub_self]⟩ = μ₀ a b := by
  classical
  have pick (x : B₀) : ∃ t : T₀, p₀ t = x ∧ (x ∉ bad → t = s₀ x) ∧ jT t = s (j x) := by
    by_cases hx : x ∉ bad
    · exact ⟨s₀ x,hs₀ x,fun _ => rfl,good x hx⟩
    have one : Function.Injective (fun a : B₀ => x-a) := fun _ _ e => sub_right_inj.mp e
    obtain ⟨a,ha⟩ := (finite.union (finite.preimage one.injOn)).exists_notMem
    let b := x-a
    have eq : a+b = x := add_sub_cancel _ _
    have ea := good a (fun h => ha (Or.inl h))
    have eb := good b (fun h => ha (Or.inr h))
    refine ⟨s₀ a+s₀ b-(κ₀.symm (μ₀ a b)).val,?_,fun h => (hx h).elim,?_⟩
    · rw [map_sub,map_add,hs₀,hs₀,show p₀ _ = 0 from (κ₀.symm (μ₀ a b)).property,sub_zero,eq]
    rw [map_sub,map_add,ea,eb,hK,hcompat,← hμ,κ.symm_apply_apply]
    change s (j a)+s (j b)-(s (j a)+s (j b)-s (j a+j b)) = _
    rw [sub_sub_cancel,← map_add,eq]
  choose secK hsK agree same using pick
  refine ⟨secK,hsK,agree,same,?_⟩
  intro a b
  apply inj
  rw [hcompat,← hμ]
  apply κ.symm.injective
  apply Subtype.ext
  rw [← hK,κ₀.symm_apply_apply,κ.symm_apply_apply]
  change jT (secK a+secK b-secK (a+b)) = s (j a)+s (j b)-s (j a+j b)
  rw [map_sub,map_add,same,same,same,map_add]
#print axioms markedGroundDescent
end Q484.HeightFull
