import Q484.HeightFull.RankMilneAction
import Q484.HeightFull.RankMilneRational
import Q484.HeightFull.RankMilneOrder
import Q484.HeightFull.RankMilneSuborder

namespace Q484.HeightFull

theorem rankMilneBridge {H G : Type*} [AddCommGroup H] [AddCommGroup G]
    {I U : Type*} (identify : H ≃+ G) (points : I → G)
    (realizes : AddMonoid.End H → U → Prop)
    (R : Subring ℂ) (act : R →+* AddMonoid.End G)
    (lift : ∀ f u, realizes f u → ∃ z : R, ∀ y, identify (f y) = act z (identify y))
    (conjugation : AddMonoid.End G) (fixed : ∀ i, conjugation (points i) = points i)
    (compat : ∀ a b : R, (b : ℂ) = star (a : ℂ) →
      ∀ y, conjugation (act a y) = act b (conjugation y))
    (span : (∀ z ∈ R, ∃ a : ℤ, z = (a : ℂ)) ∨
      ∃ η : ℂ, η ≠ star η ∧ ∀ z ∈ R, ∃ a b : ℤ, z = (a : ℂ) + b * η) :
    (∀ f u, realizes f u → ∃ n : ℤ, ∀ y, f y = n • y) ∨
    ∃ (θ c : AddMonoid.End G) (t d : ℤ), t^2 - 4*d ≠ 0 ∧
      (∀ y, θ (θ y) = t • θ y - d • y) ∧
      (∀ i, c (points i) = points i) ∧
      (∀ y, c (θ y) = t • c y - θ (c y)) ∧
      ∀ f u, realizes f u → ∃ a b : ℤ, ∀ y,
        identify (f y) = a • identify y + b • θ (identify y) := by
  have scalar (h : ∀ z ∈ R, ∃ a : ℤ, z = (a : ℂ)) :=
    fun f u hf => rankMilneRational R act identify f (lift f u hf) h
  rcases span with h | ⟨η, hn, hs⟩
  · exact Or.inl (scalar h)
  rcases rankMilneSuborder R η hn hs with h | ⟨ω, hω, ne, basis⟩
  · exact Or.inl (scalar h)
  obtain ⟨t,d,disc,eq,tr,_⟩ := rankMilneOrder R ω hω ne basis
  let w : R := ⟨ω,hω⟩
  obtain ⟨poly,comm⟩ := rankMilneAction act conjugation compat w t d eq tr
  exact Or.inr ⟨act w,conjugation,t,d,disc,poly,fixed,comm,
    fun f u hf => rankMilneQuadratic R act identify f (lift f u hf) w basis⟩

end Q484.HeightFull
#print axioms Q484.HeightFull.rankMilneBridge
