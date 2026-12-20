import Q484.HeightFull.RankMilneBridge
import Q484.HeightFull.RankMilneMultiplierConj
import Q484.HeightFull.RankMilnePeriods

namespace Q484.HeightFull

theorem rankMilneUniform {H G C : Type*} [AddCommGroup H] [AddCommGroup G] [AddCommGroup C]
    {I U : Type*} (identify : H ≃+ G) (points : I → G)
    (realizes : AddMonoid.End H → U → Prop)
    (π : ℂ →+ C) (ι : G →+ C) (sur : Function.Surjective π) (inj : Function.Injective ι)
    (Λ : ℤ × ℤ →+ ℂ) (exactness : ∀ z, π z = 0 ↔ ∃ k, Λ k = z)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * Λ (1,0) + b * Λ (0,1))
    (conjugation : AddMonoid.End G) (fixed : ∀ i, conjugation (points i) = points i)
    (hc : ∀ z x, π z = ι x → π (star z) = ι (conjugation x))
    (lift : ∀ f u, realizes f u → ∃ a : ℂ, ∀ z x, π z = ι x →
      π (a*z) = ι (identify (f (identify.symm x)))) :
    (∀ f u, realizes f u → ∃ n : ℤ, ∀ y, f y = n • y) ∨
    ∃ (θ c : AddMonoid.End G) (t d : ℤ), t^2 - 4*d ≠ 0 ∧
      (∀ y, θ (θ y) = t • θ y - d • y) ∧
      (∀ i, c (points i) = points i) ∧
      (∀ y, c (θ y) = t • c y - θ (c y)) ∧
      ∀ f u, realizes f u → ∃ a b : ℤ, ∀ y,
        identify (f y) = a • identify y + b • θ (identify y) := by
  refine rankMilneBridge identify points realizes (rankMilneMultiplier π ι)
    (rankMilneRep π ι sur inj) ?lift conjugation fixed
    (rankMilneMultiplierConj π ι sur inj conjugation hc) ?span
  case span =>
    obtain ⟨η,ne,h⟩ := rankMilnePeriods Λ π exactness span
    refine Or.inr ⟨η,ne,fun a ha => h a ?_⟩
    obtain ⟨f,hf⟩ := ha
    intro z hz
    simpa using hf z 0 (by simpa using hz)
  case lift =>
    intro f u hf
    obtain ⟨a,ha⟩ := lift f u hf
    let g := identify.toAddMonoidHom.comp (f.comp identify.symm.toAddMonoidHom)
    obtain ⟨r,hr⟩ := rankMilneMultiplierLift π ι sur inj g a ha
    refine ⟨r,fun y => ?_⟩
    have h := hr (identify y)
    change identify (f (identify.symm (identify y))) = _ at h
    rwa [identify.symm_apply_apply] at h

end Q484.HeightFull
#print axioms Q484.HeightFull.rankMilneUniform
